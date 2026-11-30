From Stdlib Require Import List.
From TcSolvers Require Import common.proofs.Semantics common.Interfaces.

Set Implicit Arguments.

(** The part of a solver state used by its public specifications. *)
Module Type STORE (V : VAR) (D : DOMAIN) (M : MAP V).
  Parameter state : Type.
  Parameter sigma : state -> M.t D.t.
  Parameter sigma_value : state -> V.t -> D.t.
End STORE.

Module Type TRANSFER (V : VAR) (D : DOMAIN).
  Parameter rhs observation : Type.
  Parameter observed_sides : observation -> list (V.t * D.t).
  Parameter observed_spawns : observation -> list V.t.
  Parameter observes_at : (V.t -> D.t) -> rhs -> observation -> Prop.
  Parameter rhs_observes : rhs -> observation -> Prop.
  Parameter rhs_eval_with : (V.t -> option D.t) ->
    rhs -> D.t -> list (V.t * D.t) -> list (V.t * D.t) -> Prop.
  Parameter rhs_dependencies_monotone rhs_effects_monotone : rhs -> Prop.
End TRANSFER.

(** Legacy state contract for internal proofs and legacy interfaces.
    The public contract is [Partial]. Side bounds here use a bottom-defaulting
    lookup and do not require side targets to be materialized. *)
Module Make (V : VAR) (D : DOMAIN) (M : MAP V)
  (Transfer : TRANSFER V D)
  (R : STORE V D M).

  Definition monotonic_system (tf : V.t -> Transfer.rhs) : Prop := forall owner,
    Transfer.rhs_dependencies_monotone (tf owner) /\
    Transfer.rhs_effects_monotone (tf owner).

  (** Spawns are allowed; only side contributions are excluded. *)
  Definition no_side_effects (tf : V.t -> Transfer.rhs) : Prop :=
    forall owner result, Transfer.rhs_observes (tf owner) result ->
      Transfer.observed_sides result = nil.

  Definition solved (final : R.state) (owner : V.t) : Prop :=
    exists value, M.lookup (R.sigma final) owner = Some value.

  Definition replay (final : R.state) :=
    Transfer.rhs_eval_with (fun target => M.lookup (R.sigma final) target).

  (** A covered constraint can be replayed, satisfies its value bounds, and
      keeps every spawn in the materialized store. *)
  Definition owner_post_solution (tf : V.t -> Transfer.rhs)
    (final : R.state) (owner : V.t) : Prop :=
    (exists direct reads effects, replay final (tf owner) direct reads effects) /\
    (forall direct reads effects, replay final (tf owner) direct reads effects ->
      D.leq direct (R.sigma_value final owner) = true /\
      (forall target value, In (target, value) effects ->
        D.leq value (R.sigma_value final target) = true)) /\
    (forall result, Transfer.observes_at (R.sigma_value final) (tf owner) result ->
      forall target, In target (Transfer.observed_spawns result) -> solved final target).

  (** Roots are covered; all materialized constraints, including spawned
      unknowns and their descendants, form the post-solution. *)
  Definition correct_final_state (tf : V.t -> Transfer.rhs)
    (roots : list V.t) (final : R.state) : Prop :=
    (forall owner, In owner roots -> solved final owner) /\
    (forall owner, solved final owner -> owner_post_solution tf final owner).

  (** Replay existence rules out vacuous fixedness on an incomplete store.
      [input] selects the direct result or includes incoming contributions. *)
  Definition narrowing_fixed_with (narrow : D.t -> D.t -> D.t)
    (input : R.state -> V.t -> D.t -> D.t)
    (tf : V.t -> Transfer.rhs) (final : R.state) : Prop :=
    forall owner, solved final owner ->
      (exists direct reads effects, replay final (tf owner) direct reads effects) /\
      (forall direct reads effects, replay final (tf owner) direct reads effects ->
        let value := R.sigma_value final owner in
        let narrowed := narrow value (input final owner direct) in
        D.leq narrowed value = true /\ D.leq value narrowed = true).
End Make.

(** The paper's state contract uses the actual stored domain. No operation
    laws or finiteness assumptions are part of the definition. *)
Module Partial (V : VAR) (D : DOMAIN) (M : MAP V)
  (CS : Specification.TREES V D)
  (Sem : Semantics.SEMANTICS V D CS) (R : STORE V D M).

  Definition state_valuation (final : R.state) : Sem.partial_valuation :=
    fun target => M.lookup (R.sigma final) target.

  Definition solved (final : R.state) (target : V.t) : Prop :=
    Sem.defined (state_valuation final) target.

  Definition post_solution := Sem.post_solution.
  Definition solution_le := Sem.solution_le.
  Definition least_solution := Sem.least_solution.

  Definition correct_final_state (tf : CS.system) (roots : list V.t)
    (final : R.state) : Prop := post_solution tf roots (state_valuation final).

  Definition least_final_state (tf : CS.system) (roots : list V.t)
    (final : R.state) : Prop := least_solution tf roots (state_valuation final).

  Module LegacyTransfer.
    Definition rhs := CS.rhs.
    Definition observation := Sem.observation.
    Definition observed_sides := Sem.observed_sides.
    Definition observed_spawns := Sem.observed_spawns.
    Definition observes_at := Sem.observes_at.
    Definition rhs_observes := Sem.rhs_observes.
    Definition rhs_eval_with := Sem.rhs_eval_with.
    Definition rhs_dependencies_monotone := Sem.rhs_dependencies_monotone.
    Definition rhs_effects_monotone := Sem.rhs_effects_monotone.
  End LegacyTransfer.
  Module Legacy := Make V D M LegacyTransfer R.

  Definition monotonic_system := Legacy.monotonic_system.
  Definition no_side_effects := Legacy.no_side_effects.
  Definition replay := Legacy.replay.
  Definition narrowing_fixed_with := Legacy.narrowing_fixed_with.

  Definition owner_post_solution (tf : CS.system) (final : R.state) (owner : V.t) : Prop :=
    exists owner_value, state_valuation final owner = Some owner_value /\
      exists result, Sem.valid_observation (state_valuation final) (tf owner) result /\
        Sem.observation_bounds (state_valuation final) owner_value result.

  Lemma correct_owner tf roots final owner :
    correct_final_state tf roots final -> solved final owner -> owner_post_solution tf final owner.
  Proof.
    intros [_ Hpost] [value Hvalue]. exists value. split; [exact Hvalue |].
    apply Hpost; exact Hvalue.
  Qed.

  Lemma owner_observation_bounds tf final owner :
    owner_post_solution tf final owner ->
    forall result, Sem.valid_observation (state_valuation final) (tf owner) result ->
    exists value, state_valuation final owner = Some value /\
      Sem.observation_bounds (state_valuation final) value result.
  Proof.
    intros [value [Hvalue [witness [Hvalid Hbounds]]]] result Hresult.
    exists value. split; [exact Hvalue |].
    rewrite <- (Sem.valid_observation_unique Hvalid Hresult). exact Hbounds.
  Qed.

  Definition side_targets_defined (tf : CS.system) (final : R.state) : Prop :=
    forall owner owner_value, state_valuation final owner = Some owner_value ->
      forall result, Sem.valid_observation (state_valuation final) (tf owner) result ->
      forall target contribution, In (target, contribution) (Sem.observed_sides result) ->
        solved final target.

  (** Numerical replay correctness becomes the paper contract once the solver
      supplies side-target materialization. All semantic relations are shared. *)
  Theorem of_legacy :
    (forall final target, R.sigma_value final target =
      Sem.default_value (state_valuation final) target) ->
    forall tf roots final,
      Legacy.correct_final_state tf roots final -> side_targets_defined tf final ->
      correct_final_state tf roots final.
  Proof.
    intros Hlookup tf roots final [Hroots Howners] Hclosed.
    split; [exact Hroots |].
    intros owner owner_value Howner.
    destruct (Howners owner (ex_intro _ owner_value Howner))
      as [[direct [reads [sides Hreplay]]] [Hbounds Hspawns]].
    destruct (Sem.replay_valid_observation Hreplay)
      as [result [Hvalid [Hdirect [Hreads Hsides]]]].
    exists result. split; [exact Hvalid |].
    destruct (Hbounds direct reads sides Hreplay) as [Hd He].
    split.
    - change (D.leq (Sem.observed_direct result) owner_value = true).
      rewrite Hdirect. rewrite Hlookup in Hd.
      unfold Sem.default_value in Hd.
      rewrite Howner in Hd. exact Hd.
    - split.
      + intros target contribution Hin.
        change (In (target, contribution) (Sem.observed_sides result)) in Hin.
        destruct (Hclosed owner owner_value Howner result Hvalid target contribution Hin)
          as [target_value Htarget].
        exists target_value. split; [exact Htarget |].
        rewrite Hsides in Hin. specialize (He target contribution Hin).
        rewrite Hlookup in He.
        unfold Sem.default_value in He.
        rewrite Htarget in He. exact He.
      + intros target Hin. apply (Hspawns result); [|exact Hin].
        split; [exact (proj1 Hvalid) |].
        intros read value Hread. rewrite Hlookup.
        change (value = match state_valuation final read with
          Some value => value | None => D.bottom end).
        unfold state_valuation.
        rewrite (proj2 Hvalid read value Hread). reflexivity.
  Qed.
  Theorem fixed_to_model :
    (forall final target, R.sigma_value final target = Sem.default_value (state_valuation final) target) ->
    forall narrow input tf final,
      narrowing_fixed_with narrow input tf final ->
      Sem.narrowing_fixed_with narrow (input final) tf (state_valuation final).
  Proof.
    intros Hvalue narrow input tf final Hfixed owner value Hlookup.
    destruct (Hfixed owner (ex_intro _ value Hlookup)) as [[direct [reads [sides Hreplay]]] Hall].
    split.
    - destruct (Sem.replay_valid_observation Hreplay) as [result [Hvalid _]].
      exists result; exact Hvalid.
    - intros result Hvalid.
      pose proof (Hall _ _ _ (Sem.valid_observation_replay Hvalid)) as Hbound.
      assert (Hstored : R.sigma_value final owner = value).
      { rewrite Hvalue. unfold Sem.default_value. now rewrite Hlookup. }
      now rewrite Hstored in Hbound.
  Qed.

End Partial.
