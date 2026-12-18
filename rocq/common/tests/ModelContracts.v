(** Test the store-returning API through the public state-returning theorems.
    The client supplies its state type separately so the tests need no fields
    of the solver's state record. *)
From TcSolvers Require Import common.Specification.
Set Implicit Arguments.

Module Type STATE.
  Parameter t : Type.
End STATE.

Module Type MACHINE (V : VAR) (D : DOMAIN) (M : MAP V)
    (T : TREES V D) (State : STATE).
  Parameter sigma : State.t -> M.t D.t.
  Parameter solve_fuel : nat -> T.system -> list V.t -> option State.t.
  Definition solve_values_fuel fuel tf roots :=
    match solve_fuel fuel tf roots with
    | Some final => Some (sigma final)
    | None => None
    end.
End MACHINE.

Module Type PROPERTIES (V : VAR) (D : DOMAIN) (T : TREES V D).
  Parameter structural_support : T.system -> list V.t -> Prop.
  Parameter post_solution : T.system -> list V.t -> (V.t -> option D.t) -> Prop.
  Parameter monotonic_system : T.system -> Prop.
  Parameter least_solution : T.system -> list V.t -> (V.t -> option D.t) -> Prop.
End PROPERTIES.

Module Type CLIENT (V : VAR) (D : DOMAIN) (M : MAP V) (T : TREES V D)
    (Sem : PROPERTIES V D T) (State : STATE).
  Declare Module R : MACHINE V D M T State.
  Parameter Finite : T.system -> list V.t -> Prop.
  Parameter finite_of_structural_support : forall tf roots,
    Sem.structural_support tf roots -> Finite tf roots.
End CLIENT.

Module Type CORRECT (V : VAR) (D : DOMAIN) (M : MAP V) (T : TREES V D)
    (Sem : PROPERTIES V D T) (State : STATE).
  Include CLIENT V D M T Sem State.
  Parameter successful_run_correct : forall fuel tf roots final,
    R.solve_fuel fuel tf roots = Some final ->
    Sem.post_solution tf roots (fun x => M.lookup (R.sigma final) x).
  Parameter total_correct : forall tf roots, Finite tf roots ->
    exists fuel final, R.solve_fuel fuel tf roots = Some final /\
      Sem.post_solution tf roots (fun x => M.lookup (R.sigma final) x).
  Parameter fuel_stable : forall fuel extra tf roots final,
    R.solve_fuel fuel tf roots = Some final ->
    R.solve_fuel (fuel + extra) tf roots = Some final.
End CORRECT.

Module Type LEAST (V : VAR) (D : DOMAIN) (M : MAP V) (T : TREES V D)
    (Sem : PROPERTIES V D T) (State : STATE).
  Include CLIENT V D M T Sem State.
  Parameter successful_run_least : forall fuel tf roots final, Sem.monotonic_system tf ->
    R.solve_fuel fuel tf roots = Some final ->
    Sem.least_solution tf roots (fun x => M.lookup (R.sigma final) x).
  Parameter total_least_solution : forall tf roots, Finite tf roots -> Sem.monotonic_system tf ->
    exists fuel final, R.solve_fuel fuel tf roots = Some final /\
      Sem.least_solution tf roots (fun x => M.lookup (R.sigma final) x).
End LEAST.

Module Correctness (V : VAR) (D : DOMAIN) (M : MAP V) (T : TREES V D)
    (Sem : PROPERTIES V D T) (State : STATE) (C : CORRECT V D M T Sem State).
  Import C.
  Theorem store_total_correct tf roots : Finite tf roots ->
    exists fuel values, R.solve_values_fuel fuel tf roots = Some values /\
      Sem.post_solution tf roots (fun x => M.lookup values x).
  Proof.
    intro Hfinite; destruct (total_correct Hfinite) as [fuel [final [Hrun Hpost]]].
    exists fuel, (R.sigma final); split.
    - unfold R.solve_values_fuel; now rewrite Hrun.
    - exact Hpost.
  Qed.

  Theorem store_successful_correct fuel tf roots values :
    R.solve_values_fuel fuel tf roots = Some values ->
    Sem.post_solution tf roots (fun x => M.lookup values x).
  Proof.
    intro Hrun; unfold R.solve_values_fuel in Hrun.
    destruct (R.solve_fuel fuel tf roots) as [final|] eqn:Hfinal;
      [|discriminate].
    inversion Hrun; subst values.
    exact (@successful_run_correct fuel tf roots final Hfinal).
  Qed.

  Theorem store_fuel_stable fuel extra tf roots values :
    R.solve_values_fuel fuel tf roots = Some values ->
    R.solve_values_fuel (fuel + extra) tf roots = Some values.
  Proof.
    unfold R.solve_values_fuel.
    destruct (R.solve_fuel fuel tf roots) as [final|] eqn:Hfinal;
      [|discriminate].
    rewrite (@fuel_stable fuel extra tf roots final Hfinal).
    exact (fun H => H).
  Qed.
End Correctness.

Module Leastness (V : VAR) (D : DOMAIN) (M : MAP V) (T : TREES V D)
    (Sem : PROPERTIES V D T) (State : STATE) (C : LEAST V D M T Sem State).
  Import C.
  Theorem store_total_least tf roots : Finite tf roots -> Sem.monotonic_system tf ->
    exists fuel values, R.solve_values_fuel fuel tf roots = Some values /\
      Sem.least_solution tf roots (fun x => M.lookup values x).
  Proof.
    intros Hfinite Hmono; destruct (total_least_solution Hfinite Hmono) as [fuel [final [Hrun Hleast]]].
    exists fuel, (R.sigma final); split.
    - unfold R.solve_values_fuel; now rewrite Hrun.
    - exact Hleast.
  Qed.

  Theorem store_successful_least fuel tf roots values : Sem.monotonic_system tf ->
    R.solve_values_fuel fuel tf roots = Some values ->
    Sem.least_solution tf roots (fun x => M.lookup values x).
  Proof.
    intros Hmono Hrun; unfold R.solve_values_fuel in Hrun.
    destruct (R.solve_fuel fuel tf roots) as [final|] eqn:Hfinal;
      [|discriminate].
    inversion Hrun; subst values.
    exact (@successful_run_least fuel tf roots final Hmono Hfinal).
  Qed.
End Leastness.
