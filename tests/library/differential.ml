type rhs = Ret of int | Get of int * (int -> rhs)
         | Spawn of int * rhs | Side of int * int * rhs

module V = struct type t = int let eq_dec = Int.equal let equal = Int.equal let hash _ = 0 end
module D = struct
  type t = int
  let bottom = 0
  let leq = ( <= )
  let join = max
end
module WN = struct
  let widen _ _ = 5
  let narrow old input = max input (old - 1)
end
module Set = struct
  type t = int list
  let empty = []
  let mem = List.mem
  let add x xs = if mem x xs then xs else x :: xs
  let elements xs = xs
end
module Map = struct
  type 'a t = (int * 'a) list
  let empty = []
  let lookup xs x = List.assoc_opt x xs
  let update xs x v = (x, v) :: List.remove_assoc x xs
  let values entries = List.map snd entries
end
module Domain = struct include D include WN end
let current = ref (fun _ -> Ret 0)
let rhsless = ref []
module System = struct
  type v = int
  type d = int
  module Var = struct
    type t = int
    let equal = Int.equal
    let var_id = string_of_int
    let pretty_trace () = string_of_int
  end
  module Dom = struct
    type t = int
    let bot () = 0
    let equal = Int.equal
    let leq = D.leq
    let join = D.join
    let widen = WN.widen
    let narrow = WN.narrow
    let show = string_of_int
  end
  let rec eval get side spawn = function
    | Ret d -> d
    | Get (x,k) -> eval get side spawn (k (get x))
    | Side (x,d,k) -> side x d; eval get side spawn k
    | Spawn (x,k) -> spawn x; eval get side spawn k
  let system x = if List.mem x !rhsless then None
    else Some (fun get side spawn -> eval get side spawn (!current x))
end
module Arg = struct
  let should_prune = false
  let should_verify = false
  let should_warn = false
  let should_save_run = false
end
module H = Batteries.Hashtbl.Make (struct
  type t = int let equal = Int.equal let hash = Hashtbl.hash
end)
let rec add_constant d = function
  | Ret v -> Ret (max v d)
  | Get (x,k) -> Get (x, fun v -> add_constant d (k v))
  | Spawn (x,k) -> Spawn (x, add_constant d k)
  | Side (x,v,k) -> Side (x,v, add_constant d k)

module F00 = struct let side_effect_phase_reset = false let dead_side_elimination = false let recompute_controlled = true end
module F01 = struct let side_effect_phase_reset = false let dead_side_elimination = true let recompute_controlled = true end
module F10 = struct let side_effect_phase_reset = true let dead_side_elimination = false let recompute_controlled = true end
module F11 = struct let side_effect_phase_reset = true let dead_side_elimination = true let recompute_controlled = true end
module F00Off = struct include F00 let recompute_controlled = false end
module F01Off = struct include F01 let recompute_controlled = false end
module F10Off = struct include F10 let recompute_controlled = false end
module F11Off = struct include F11 let recompute_controlled = false end
module type SOLVER = Tc_solvers.SOLVER with type variable = int and type value = int

let comparisons = ref 0

(* Each extraction defines its own tree and state types. The same translation
   and store comparison apply to every solver with this interface. *)
module type REFERENCE = sig
  module ConstraintSystem : sig
    type rhs =
      | Ret of int
      | Get of int * (int -> rhs)
      | Side of int * int * rhs
      | Spawn of int * rhs
  end
  type state
  val solve_fuel : int -> (int -> ConstraintSystem.rhs) -> int list -> state option
  val sigma : state -> (int * int) list
end

let reference (module R : REFERENCE) label body roots =
  let module C = R.ConstraintSystem in
  let rec convert = function
    | Ret d -> C.Ret d
    | Get (x,k) -> C.Get (x, fun d -> convert (k d))
    | Side (x,d,k) -> C.Side (x,d,convert k)
    | Spawn (x,k) -> C.Spawn (x,convert k)
  in
  match R.solve_fuel 100000 (fun x -> convert (body x)) roots with
  | Some final -> R.sigma final
  | None -> failwith (label ^ ": extracted reference exhausted fuel")

let check (module L : SOLVER) goblint extracted label starts missing tf roots =
  current := tf; rhsless := missing;
  let actual = L.solve ~initial:starts System.system roots in
  let expected_g = fst (goblint starts roots None) in
  let bindings = ref [] in
  L.iter (fun x d -> bindings := (x,d) :: !bindings) actual;
  List.iter (fun (x,d) ->
    if H.find_option expected_g x <> Some d then
      failwith (label ^ ": Goblint mismatch at " ^ string_of_int x)) !bindings;
  assert (H.length expected_g = List.length !bindings);
  (* The extracted machines take starts as RHS constants and extra roots. *)
  let start x = List.fold_left (fun d (y,v) -> if x=y then max d v else d) 0 starts in
  let body x = add_constant (start x) (if List.mem x missing then Ret 0 else tf x) in
  let expected = reference extracted label body (roots @ List.map fst starts) in
  let sorted = List.sort Stdlib.compare in
  incr comparisons;
  if sorted expected <> sorted !bindings then begin
    let show bindings = String.concat ";"
      (List.map (fun (x,d) -> Printf.sprintf "%d=%d" x d) (sorted bindings)) in
    failwith (Printf.sprintf "%s: extracted reference [%s], adapter [%s]"
      label (show expected) (show !bindings))
  end;
  List.iter (fun (x,d) -> assert (L.mem actual x && L.value actual x = d)) !bindings;
  assert (not (L.mem actual 999) && L.value actual 999 = D.bottom);
  let fresh = L.solve (fun _ -> None) [] in
  assert (not (L.mem fresh 0));
  List.iter (fun (x,d) -> assert (L.value actual x = d)) !bindings;
  let exception Callback_failure in
  (try ignore (L.solve (fun _ -> raise Callback_failure) [0]); assert false
   with Callback_failure -> ());
  (try ignore (L.solve (fun _ -> Some (fun _ _ _ -> raise Callback_failure)) [0]); assert false
   with Callback_failure -> ());
  let recovered = L.solve (fun _ -> Some (fun _ _ _ -> 1)) [0] in
  assert (L.value recovered 0 = 1)

module CheckPolicy
  (U : Tc_solvers.UPDATE with type variable = int and type value = int)
  (GU : Slrtc_update.UPDATE) = struct
  module LSimple = Tc_solvers.Slr.Simple.Make (V) (D) (U)
  module GSimple = Slrtc_simple.SLRTC (GU) (Arg) (System) (H)
  module ESimple = Tc_solvers_extracted_simple.Simple.FirstDiscovery (V) (D) (U) (Set) (Map)

  module Restarting (F : Tc_solvers.FEATURES) = struct
    module Library = Tc_solvers.Slr.Restarting.Make (V) (D) (U) (F)
    module Goblint = Slrtc_restarting.Make (Slrtc_restarting.Control) (F) (GU) (Arg) (System) (H)
    module Flags = struct
      let restart_side_phases = F.side_effect_phase_reset
      let eliminate_dead_sides = F.dead_side_elimination
      let recompute_controlled = F.recompute_controlled
    end
    module Extracted =
      Tc_solvers_extracted_restarting.Restarting.FirstDiscovery (V) (D) (U) (Set) (Map) (Flags)
    let check = check (module Library) Goblint.solve (module Extracted)
  end

  module R00 = Restarting (F00)
  module R01 = Restarting (F01)
  module R10 = Restarting (F10)
  module R11 = Restarting (F11)
  module R00Off = Restarting (F00Off)
  module R01Off = Restarting (F01Off)
  module R10Off = Restarting (F10Off)
  module R11Off = Restarting (F11Off)

  let solvers = [
    "Simple", check (module LSimple) GSimple.solve (module ESimple);
    "R00", R00.check; "R01", R01.check; "R10", R10.check; "R11", R11.check;
    "R00Off", R00Off.check; "R01Off", R01Off.check;
    "R10Off", R10Off.check; "R11Off", R11Off.check;
  ]
end

let controlled_owner = function
  | 0 -> Get (1, fun _ -> Ret 1)
  | 1 -> Get (0, fun _ -> Ret 0)
  | _ -> Ret 0

let run_cases policy solvers =
  let test ?(starts=[]) ?(missing=[]) name tf roots =
    List.iter (fun (solver, run) ->
      run (policy ^ " " ^ name ^ " " ^ solver) starts missing tf roots) solvers
  in
  test "empty" (fun _ -> Ret 0) [];
  test "ordinary cycle and duplicate roots" (function
    | 0 -> Get (1, fun v -> Ret v) | 1 -> Get (0, fun _ -> Ret 1) | _ -> Ret 0) [0;0];
  test "controlled owner without a self-read" controlled_owner [0];
  test "effectful local-repair witness" (function
    | 0 -> Side (3,1,Ret 1)
    | 1 -> Get (2, fun v -> Side (2,min v 1,Ret (max v 1)))
    | 2 -> Get (0, fun v -> Side (1,1,Ret (min v 1)))
    | 3 -> Get (1, fun _ -> Ret 2) | _ -> Ret 0) [0];
  test "repeated source-target publication" (function
    | 0 -> Get (1, fun v -> Ret v)
    | 1 -> Get (0, fun _ -> Get (1, fun own ->
        Side (3,max 1 (min own 2),Side (3,2,Get (3,fun v -> Ret (if v<=2 then 1 else 2))))))
    | 2 -> Side (0,3,Ret 0) | _ -> Ret 0) [0;2];
  test "masked contribution and dynamic reads" (function
    | 0 -> Get (0,fun own -> if own=0 then Side (3,1,Ret 1) else
        Get (4,fun _ -> Side (3,2,Get (3,fun v -> Ret (if v<=3 then 1 else 3)))))
    | 4 -> Get (0,fun _ -> Side (3,3,Ret 0)) | _ -> Ret 0) [0];
  test "stale read after higher solve" (function
    | 0 -> Get (0,fun own -> if own=0 then Ret 1 else Side (1,0,
        Get (2,fun a -> Get (1,fun _ -> Ret (max 1 a)))))
    | 1 -> Side (2,2,Ret 0) | _ -> Ret 1) [0];
  test "spawns and side-only non-root" (function
    | 0 -> Spawn (1,Side (2,2,Ret 1)) | 1 -> Side (2,1,Ret 0) | _ -> Ret 0) [0];
  test "initial self-read starts at bottom" ~starts:[0,1] (function
    | 0 -> Get (0, fun v -> Side (1,v,Ret (min (v+1) 2))) | _ -> Ret 0) [0];
  test "initial contribution to a controlled owner" ~starts:[0,2] (function
    | 0 -> Side (1,1,Ret 0) | _ -> Ret 0) [0];
  test "duplicate starts without roots" ~starts:[3,3;3,1] ~missing:[3]
    (fun _ -> Ret 0) [];
  let read_before_seed = function
    | 0 -> Get (1, fun v -> Side (2,v,Ret v)) | 1 -> Ret 2 | _ -> Ret 0 in
  test "read before the initial variable is seeded" ~starts:[1,1] read_before_seed [0];
  test "bottom start still demands its RHS" ~starts:[1,0] read_before_seed [0];
  test "side effect before reading an initialized RHS-less target"
    ~starts:[1,1] ~missing:[1] (function
      | 0 -> Side (1,2,Get (1, fun v -> if v = 1 then Spawn (2,Ret v) else Ret v))
      | _ -> Ret 0) [0];
  test "initial values, duplicate contributions, RHS-less owner"
    ~starts:[0,1;0,2;3,3] ~missing:[3] (function
      | 0 -> Side (1,1,Ret 0) | _ -> Ret 0) [0];
  test "independent higher publications" (function
    | 0 -> Side (1,1,Side (2,2,Side (3,3,Ret 1)))
    | _ -> Ret 0) [0];
  test "higher work invalidates an earlier source read" (function
    | 0 -> Get (4,fun v -> Side (1,1,Side (2,2,Side (3,3,Ret (max 1 v)))))
    | 2 -> Side (4,2,Ret 0)
    | 3 -> Side (4,3,Ret 0)
    | _ -> Ret 0) [0];
  test "disappearing side contributions" (function
    | 0 -> Ret 0
    | 2 -> Get (0, fun v -> if v > 0 then Ret 0 else Side (1,2,Ret 0))
    | 3 -> Side (0,1,Ret 0) | _ -> Ret 0) [0;2;3];
  test "bottom owner remains distinguishable from absent" (fun _ -> Ret 0) [0];
  test "later root waits for discovered work" (function
    | 0 -> Side (1,1,Ret 0) | 2 -> Get (1,fun v -> Ret v) | _ -> Ret 0) [0;2]

module TwoCopy = Tc_solvers.Update.TwoCopy (V) (Domain)
module WidenNarrow = Tc_solvers.Update.WidenNarrow (V) (Domain)
module Join = Tc_solvers.Update.Join (V) (D)
module CopyChecks = CheckPolicy (TwoCopy) (Slrtc_update.CopyUpdate)
module WNChecks = CheckPolicy (WidenNarrow) (Slrtc_update.WNUpdate)
module GoblintJoin (S : Goblint_constraint.ConstrSys.DemandEqConstrSys) = struct
  type phase = unit
  let initial_phase _ _ = ()
  let update _ _ _ old input = (), S.Dom.join old input
end
module JoinChecks = CheckPolicy (Join) (GoblintJoin)

(* Only Restarting offers this choice. Run the same cycle with each setting. *)
let check_recomputation () =
  let module Enabled = WNChecks.R11.Library in
  let module Disabled = WNChecks.R11Off.Library in
  let system x = Some (fun get side spawn -> System.eval get side spawn (controlled_owner x)) in
  assert (Enabled.value (Enabled.solve system [0]) 0 = 1);
  assert (Disabled.value (Disabled.solve system [0]) 0 = 5)

let () =
  run_cases "TwoCopy" CopyChecks.solvers;
  run_cases "WidenNarrow" WNChecks.solvers;
  run_cases "Join" JoinChecks.solvers;
  check_recomputation ();
  Printf.printf "library: %d differential cases match Goblint and the extracted references\n"
    !comparisons
