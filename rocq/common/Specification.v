From Stdlib Require Import List Sorting.Permutation.
From TcSolvers Require Export common.Interfaces.
Import ListNotations.
Set Implicit Arguments.

(** Client operation laws and the shared mathematical model.
    Proofs and internal replay/support representations are in common/proofs. *)
Module Type TREES (V : VAR) (D : DOMAIN).
  Inductive rhs : Type :=
  | Ret : D.t -> rhs
  | Get : V.t -> (D.t -> rhs) -> rhs
  | Side : V.t -> D.t -> rhs -> rhs
  | Spawn : V.t -> rhs -> rhs.
  Definition system := V.t -> rhs.
End TREES.

(** Constraint systems shared by all solver variants. *)
Module Syntax (V : VAR) (D : DOMAIN).

  Inductive rhs : Type :=
  | Ret : D.t -> rhs
  | Get : V.t -> (D.t -> rhs) -> rhs
  | Side : V.t -> D.t -> rhs -> rhs
  | Spawn : V.t -> rhs -> rhs.

  Definition system := V.t -> rhs.

End Syntax.

Module Values (V : VAR) (D : DOMAIN).
  Definition partial_valuation := V.t -> option D.t.

  Definition defined (values : partial_valuation) (variable : V.t) : Prop :=
    exists value, values variable = Some value.

  (** Ordering includes domain inclusion; [upper] need not have finite domain. *)
  Definition solution_le (lower upper : partial_valuation) : Prop :=
    forall variable value, lower variable = Some value ->
      exists upper_value, upper variable = Some upper_value /\
        D.leq value upper_value = true.

  Record observation : Type := {
    observed_direct : D.t;
    observed_reads : list (V.t * D.t);
    observed_sides : list (V.t * D.t);
    observed_spawns : list V.t;
  }.

  (** Exact equality is essential: the read value selects a continuation. *)
  Definition reads_valid (values : partial_valuation) (result : observation) : Prop :=
    forall target value,
      List.In (target, value) (observed_reads result) ->
      values target = Some value.

  Definition observation_bounds (values : partial_valuation)
    (owner_value : D.t) (result : observation) : Prop :=
    D.leq (observed_direct result) owner_value = true /\
    (forall target contribution,
      List.In (target, contribution) (observed_sides result) ->
      exists target_value, values target = Some target_value /\
        D.leq contribution target_value = true) /\
    (forall target, List.In target (observed_spawns result) ->
      defined values target).

  Definition list_included {A : Type}
    (lower upper : list A) : Prop :=
    forall value, List.In value lower -> List.In value upper.

  Definition valued_events_le
    (lower upper : list (V.t * D.t)) : Prop :=
    forall target lower_value,
      List.In (target, lower_value) lower ->
      exists upper_value,
        List.In (target, upper_value) upper /\
        D.leq lower_value upper_value = true.

  Definition common_read_values_le
    (lower upper : observation) : Prop :=
    forall target lower_value upper_value,
      List.In (target, lower_value) (observed_reads lower) ->
      List.In (target, upper_value) (observed_reads upper) ->
      D.leq lower_value upper_value = true.

  Record effects_le (lower upper : observation) : Prop := {
    direct_effect_le :
      D.leq (observed_direct lower) (observed_direct upper) = true;
    side_effects_le :
      valued_events_le (observed_sides lower) (observed_sides upper);
    spawn_effects_le :
      list_included (observed_spawns lower) (observed_spawns upper);
  }.

End Values.

Module Make (V : VAR) (D : DOMAIN) (CS : TREES V D).
  Include Values V D.

  (** A structural observation records every read, side effect, and spawn of
      one path through a transfer tree. *)
  Inductive rhs_observes : CS.rhs -> observation -> Prop :=
  | ObserveRet :
      forall direct,
        rhs_observes (CS.Ret direct)
          {| observed_direct := direct;
             observed_reads := [];
             observed_sides := [];
             observed_spawns := [] |}
  | ObserveGet :
      forall target value next result,
        rhs_observes (next value) result ->
        rhs_observes (CS.Get target next)
          {| observed_direct := observed_direct result;
             observed_reads :=
               (target, value) :: observed_reads result;
             observed_sides := observed_sides result;
             observed_spawns := observed_spawns result |}
  | ObserveSide :
      forall target payload next result,
        rhs_observes next result ->
        rhs_observes (CS.Side target payload next)
          {| observed_direct := observed_direct result;
             observed_reads := observed_reads result;
             observed_sides :=
               (target, payload) :: observed_sides result;
             observed_spawns := observed_spawns result |}
  | ObserveSpawn :
      forall target next result,
        rhs_observes next result ->
        rhs_observes (CS.Spawn target next)
          {| observed_direct := observed_direct result;
             observed_reads := observed_reads result;
             observed_sides := observed_sides result;
             observed_spawns :=
               target :: observed_spawns result |}.

  (** A read requires a binding. [Some D.bottom] counts as defined. *)
  Definition valid_observation
    (values : partial_valuation) (body : CS.rhs) (result : observation) : Prop :=
    rhs_observes body result /\ reads_valid values result.

  (** Only owners in the domain have obligations. The witness packages exact
      read agreement, numerical bounds, and side/spawn target materialization. *)
  Definition post_solution (tf : CS.system) (roots : list V.t)
    (values : partial_valuation) : Prop :=
    (forall root, In root roots -> defined values root) /\
    (forall owner owner_value, values owner = Some owner_value ->
      exists result, valid_observation values (tf owner) result /\
        observation_bounds values owner_value result).

  Definition least_solution (tf : CS.system) (roots : list V.t)
    (values : partial_valuation) : Prop :=
    post_solution tf roots values /\
    forall upper, post_solution tf roots upper -> solution_le values upper.

  Definition observation_supported (supported : V.t -> Prop)
    (result : observation) : Prop :=
    (forall target value, In (target, value) (observed_reads result) -> supported target) /\
    (forall target value, In (target, value) (observed_sides result) -> supported target) /\
    (forall target, In target (observed_spawns result) -> supported target).

  Definition rhs_dependencies_monotone (body : CS.rhs) : Prop :=
    forall lower upper,
      rhs_observes body lower ->
      rhs_observes body upper ->
      common_read_values_le lower upper ->
      list_included
        (List.map fst (observed_reads lower))
        (List.map fst (observed_reads upper)).

  Definition rhs_effects_monotone (body : CS.rhs) : Prop :=
    forall lower upper,
      rhs_observes body lower ->
      rhs_observes body upper ->
      valued_events_le
        (observed_reads lower) (observed_reads upper) ->
      effects_le lower upper.

  Definition monotonic_system (tf : CS.system) : Prop := forall owner,
    rhs_dependencies_monotone (tf owner) /\ rhs_effects_monotone (tf owner).

  Definition no_side_effects (tf : CS.system) : Prop :=
    forall owner result, rhs_observes (tf owner) result -> observed_sides result = [].

  (** Structural support covers every branch, including every possible read
      value. It implies finite discovery for both solvers. *)
  Definition structural_support (tf : CS.system) (roots : list V.t) : Prop :=
    exists variables : list V.t,
      NoDup variables /\
      (forall root, In root roots -> In root variables) /\
      (forall owner, In owner variables ->
        forall result, rhs_observes (tf owner) result ->
          observation_supported (fun target => In target variables) result).

  (** Restarting's precision result for systems without side effects. *)
  Definition narrowing_fixed (narrow : D.t -> D.t -> D.t)
    (tf : CS.system) (values : partial_valuation) : Prop :=
    forall owner value, values owner = Some value ->
      (exists result, valid_observation values (tf owner) result) /\
      (forall result, valid_observation values (tf owner) result ->
        let narrowed := narrow value (observed_direct result) in
        D.leq narrowed value = true /\ D.leq value narrowed = true).
End Make.

(** Finite executions and the observable contracts of a returned store. *)
Inductive execution {C : Type} (next : C -> option C) : C -> C -> Prop :=
| execution_refl : forall c, execution next c c
| execution_step : forall before after final,
    next before = Some after -> execution next after final -> execution next before final.

Definition terminates_to {C A : Type} (next : C -> option C)
  (result : C -> option A) (initial : C) (final : A) : Prop :=
  exists stopped, execution next initial stopped /\ result stopped = Some final.

(** Only the head operation of a running transfer is observed. In particular
    a read continuation contributes no targets until it is actually entered. *)
Section Discovery.
  Context {V T C : Type} (next : T -> C -> option C)
    (initial : list V -> C) (current_target : C -> option V).

  Definition seen tf roots x :=
    In x roots \/ exists c, execution (next tf) (initial roots) c /\
      current_target c = Some x.

  (** Finite discovery is the termination premise. Only reachable targets
      and the roots need to lie in the finite set. *)
  Definition Finite tf roots :=
    exists variables : list V, forall x, seen tf roots x -> In x variables.

  Definition Terminates {A : Type} (result : C -> option A) tf roots :=
    exists final, terminates_to (next tf) result (initial roots) final.
End Discovery.

Definition avoids_fallback {C P : Type} (next : C -> option C) (initial : C)
  (owner_phases : C -> list P) (fallback : P) : Prop :=
  forall c, execution next initial c -> Forall (fun phase => phase <> fallback) (owner_phases c).

(** Laws required of client operations. *)
Module Type DOMAIN_LAWS (D : DOMAIN).
  Parameter leq_refl :
    forall x, D.leq x x = true.
  Parameter leq_trans :
    forall x y z,
      D.leq x y = true ->
      D.leq y z = true ->
      D.leq x z = true.
  Parameter bottom_least :
    forall x, D.leq D.bottom x = true.
  Parameter join_upper_left :
    forall x y, D.leq x (D.join x y) = true.
  Parameter join_upper_right :
    forall x y, D.leq y (D.join x y) = true.
  Parameter join_least :
    forall x y z,
      D.leq x z = true ->
      D.leq y z = true ->
      D.leq (D.join x y) z = true.
  Parameter join_commutative :
    forall x y,
      D.leq (D.join x y) (D.join y x) = true /\
      D.leq (D.join y x) (D.join x y) = true.
  Parameter join_associative :
    forall x y z,
      D.leq (D.join (D.join x y) z) (D.join x (D.join y z)) = true /\
      D.leq (D.join x (D.join y z)) (D.join (D.join x y) z) = true.
End DOMAIN_LAWS.

(** A finite segment of an update sequence, for a fixed kind and target.
    The input at every step is arbitrary. When the result is equivalent to
    the old value the solver may keep the old representative (ordinary
    updates) or store the result (side updates). Both advance the phase. *)
Section Stabilization.
  Context {P A : Type} (equiv : A -> A -> Prop) (update : P -> A -> A -> P * A).

  Definition update_step (s : P * A) (input : A) (t : P * A) :=
    let result := update (fst s) (snd s) input in
    t = result \/ (equiv (snd result) (snd s) /\ t = (fst result, snd s)).

  (** The starting pair and inputs are arbitrary. The cutoff may depend on
      the entire sequence. Choosing the first alternative at each step gives
      the literal recurrence of [update]. *)
  Definition sequence_stabilizes :=
    forall (input : nat -> A) (s : nat -> P * A),
      (forall n, update_step (s n) (input n) (s (S n))) ->
      exists N, forall n, N <= n -> equiv (snd (s (S n))) (snd (s n)).

  Inductive updates : P * A -> P * A -> Prop :=
  | updates_nil s : updates s s
  | updates_cons s input t last :
      update_step s input t -> updates t last -> updates s last.

  (** The constructive form supports induction from any initial phase and
      value to any later inequivalent value, with no numerical bound.
      See [common/proofs/Sequences.v] for the connection to the cutoff
      formulation and the logical principles needed for that conversion. *)
  Definition stabilizes :=
    well_founded (fun later earlier =>
      updates earlier later /\ ~ equiv (snd later) (snd earlier)).
End Stabilization.

Module Type UPDATE_LAWS
  (V : VAR) (D : DOMAIN) (U : UPDATE V D).

  Definition equivalent (x y : D.t) : Prop :=
    D.leq x y = true /\ D.leq y x = true.

  Parameter update_sound :
    forall is_side variable phase old input,
      D.leq input
        (snd (U.update is_side variable phase old input)) = true.

  Parameter update_stabilizes :
    forall is_side target, stabilizes equivalent (U.update is_side target).
End UPDATE_LAWS.

Module Type SET_LAWS (V : VAR) (S : SET V).
  Parameter mem_spec :
    forall x xs,
      S.mem x xs = true <-> List.In x (S.elements xs).
  Parameter empty_spec :
    forall x,
      S.mem x S.empty = false.
  Parameter add_spec :
    forall x y xs,
      S.mem x (S.add y xs) = true <->
      x = y \/ S.mem x xs = true.
End SET_LAWS.

Module Type MAP_LAWS (V : VAR) (M : MAP V).
  Parameter values_empty :
    forall A,
      M.values (M.empty A) = nil.
  Parameter lookup_empty :
    forall A x,
      M.lookup (M.empty A) x = None.
  Parameter lookup_update_same :
    forall A (m : M.t A) x value,
      M.lookup (M.update m x value) x = Some value.
  Parameter lookup_update_other :
    forall A (m : M.t A) x y value,
      x <> y ->
      M.lookup (M.update m y value) x = M.lookup m x.
  Parameter lookup_values :
    forall A (m : M.t A) x value,
      M.lookup m x = Some value ->
      List.In value (M.values m).

  (** Updating one key replaces exactly its previous value in the multiset
      exposed by [values], or adds one value when the key was absent.  This
      prevents proof-irrelevant map representation changes from changing an
      aggregate. *)
  Parameter values_update :
    forall A (m : M.t A) x value,
      exists rest,
        Permutation
          (M.values (M.update m x value))
          (value :: rest) /\
        match M.lookup m x with
        | Some previous =>
            Permutation (M.values m) (previous :: rest)
        | None =>
            Permutation (M.values m) rest
        end.
End MAP_LAWS.

(** A constructive finite-height witness.  [remaining_height] decreases on
    every strict ascending step and is insensitive to domain equivalence. *)
Module Type FINITE_HEIGHT_LAWS (D : DOMAIN) (DL : DOMAIN_LAWS D).
  Definition equivalent (left right : D.t) : Prop :=
    D.leq left right = true /\ D.leq right left = true.

  Parameter remaining_height : D.t -> nat.

  Parameter remaining_height_extensional :
    forall left right,
      equivalent left right ->
      remaining_height left = remaining_height right.

  Parameter strict_ascent_decreases :
    forall lower upper,
      D.leq lower upper = true ->
      ~ equivalent upper lower ->
      remaining_height upper < remaining_height lower.
End FINITE_HEIGHT_LAWS.

(** Updates used in a least-solution proof may not jump above a common upper
    bound. This separates minimality from stabilization in [UPDATE_LAWS]. *)
Module Type UPPER_BOUND_UPDATE_LAWS
  (V : VAR) (D : DOMAIN) (U : UPDATE V D).
  Parameter update_preserves_upper_bound :
    forall is_side variable phase old input upper,
      D.leq old upper = true ->
      D.leq input upper = true ->
      D.leq
        (snd (U.update is_side variable phase old input)) upper = true.
End UPPER_BOUND_UPDATE_LAWS.

(** Widening and narrowing operations for the zero-copy, one-box update.
    Widening receives the old value and the new input directly. *)
Module Type WIDEN_NARROW (D : DOMAIN).
  Parameter widen : D.t -> D.t -> D.t.
  Parameter narrow : D.t -> D.t -> D.t.
End WIDEN_NARROW.

(** Only Restarting's precision proof uses these laws. Narrowing is
    applied only when its input is below the old value. *)
Module Type NARROWING_LAWS
  (D : DOMAIN) (WN : WIDEN_NARROW D).

  Definition equivalent (x y : D.t) : Prop :=
    D.leq x y = true /\ D.leq y x = true.

  Parameter narrow_lower :
    forall old input,
      D.leq input old = true ->
      D.leq input (WN.narrow old input) = true.

  Parameter narrow_upper :
    forall old input,
      D.leq input old = true ->
      D.leq (WN.narrow old input) old = true.

  Parameter narrow_extensional :
    forall old old' input input',
      D.leq input old = true ->
      D.leq input' old' = true ->
      equivalent old old' ->
      equivalent input input' ->
      equivalent (WN.narrow old input) (WN.narrow old' input').
End NARROWING_LAWS.
