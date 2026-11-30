From Stdlib Require Import List Sorting.Permutation.
From TcSolvers Require Import
  common.Specification
  solvers.slr.common.DiscoveryOrderLaws
  common.JoinUpdate
  common.proofs.Semantics
  solvers.slr.simple.proofs.Correctness.

Import ListNotations.
Set Implicit Arguments.

(** Internal least-solution proof for updates that preserve every common upper bound. *)
Module Make
  (V : VAR)
  (D : DOMAIN)
  (U : UPDATE V D)
  (S : SET V)
  (M : MAP V)
  (Rk : DISCOVERY_ORDER V)
  (RankLaws : STABLE_DISCOVERY_ORDER_LAWS V Rk)
  (RankFinite : FINITE_DISCOVERY_ORDER_LAWS V Rk RankLaws)
  (DL : DOMAIN_LAWS D)
  (UL : UPDATE_LAWS V D U)
  (UBL : UPPER_BOUND_UPDATE_LAWS V D U)
  (SL : SET_LAWS V S)
  (ML : MAP_LAWS V M).

  Module Total := Correctness.Make
    V D U S M Rk RankLaws RankFinite DL UL SL ML.
  Module Sem := Total.Sem.
  Module R := Total.R.
  Definition sigma_below
    (upper : Sem.valuation) (st : R.state) : Prop :=
    forall variable,
      D.leq (R.sigma_value st variable) (upper variable) = true.

  Definition aggregates_below
    (upper : Sem.valuation) (st : R.state) : Prop :=
    forall target,
      D.leq (R.aggregate st target) (upper target) = true.

  Definition local_sides_below
    (upper : Sem.valuation) (st : R.state) : Prop :=
    forall source target value,
      M.lookup (R.lookup_map (R.local_sides st) source) target = Some value ->
      D.leq value (upper target) = true.

  Record state_below (upper : Sem.valuation) (st : R.state) : Prop := {
    state_sigma_below : sigma_below upper st;
    state_aggregates_below : aggregates_below upper st;
    state_local_sides_below : local_sides_below upper st;
  }.

  Lemma empty_state_below :
    forall upper, state_below upper R.empty_state.
  Proof.
    intros upper. constructor.
    - intros variable. unfold R.sigma_value. cbn.
      rewrite ML.lookup_empty. apply DL.bottom_least.
    - intros target. unfold R.aggregate, R.lookup_map. cbn.
      rewrite ML.lookup_empty, ML.values_empty. cbn.
      apply DL.bottom_least.
    - intros source target value Hlookup.
      unfold R.lookup_map in Hlookup. cbn in Hlookup.
      rewrite ML.lookup_empty, ML.lookup_empty in Hlookup. discriminate.
  Qed.

  Lemma join_values_le :
    forall lower upper,
      (forall value,
        List.In value lower ->
        exists bound,
          List.In bound upper /\ D.leq value bound = true) ->
      D.leq (R.join_values lower) (R.join_values upper) = true.
  Proof.
    induction lower as [|value rest IH]; intros upper Hvalues; cbn.
    - apply DL.bottom_least.
    - apply DL.join_least.
      + destruct (Hvalues value (or_introl eq_refl))
          as [bound [Hbound Hle]].
        eapply DL.leq_trans; [exact Hle |].
        eapply Total.Total.value_below_join_values. exact Hbound.
      + apply IH. intros observed Hin. apply Hvalues. now right.
  Qed.

  Lemma join_values_permutation_le :
    forall lower upper,
      Permutation lower upper ->
      D.leq (R.join_values lower) (R.join_values upper) = true.
  Proof.
    intros lower upper Hpermutation. apply join_values_le.
    intros value Hin. exists value. split.
    - eapply Permutation_in; eassumption.
    - apply DL.leq_refl.
  Qed.

  Lemma stored_contribution_below :
    forall upper st source target,
      aggregates_below upper st ->
      D.leq (R.stored_contribution st source target) (upper target) = true.
  Proof.
    intros upper st source target Haggregate.
    unfold R.stored_contribution.
    destruct (M.lookup (R.lookup_map (R.contributions st) target) source)
      as [value |] eqn:Hlookup.
    - eapply DL.leq_trans.
      + eapply Total.Total.stored_value_below_aggregate. exact Hlookup.
      + apply Haggregate.
    - apply DL.bottom_least.
  Qed.

  Lemma aggregate_update_below :
    forall upper st source target next,
      aggregates_below upper st ->
      D.leq next (upper target) = true ->
      aggregates_below upper
        (R.with_contributions st
          (R.update_map (R.contributions st) target source next)).
  Proof.
    intros upper st source target next Haggregate Hnext observed.
    destruct (V.eq_dec observed target) as [-> | Hneq].
    - unfold R.aggregate, R.update_map, R.lookup_map. cbn.
      rewrite ML.lookup_update_same.
      destruct (ML.values_update
        (R.lookup_map (R.contributions st) target) source next)
        as [rest [Hnew Hold]].
      eapply DL.leq_trans.
      + apply join_values_permutation_le. exact Hnew.
      + cbn. apply DL.join_least; [exact Hnext |].
        eapply DL.leq_trans; [|apply Haggregate].
        destruct (M.lookup
          (R.lookup_map (R.contributions st) target) source)
          as [old |] eqn:Hlookup.
        * eapply DL.leq_trans with
            (y := R.join_values (old :: rest)).
          -- cbn. apply DL.join_upper_right.
          -- unfold R.aggregate.
             apply join_values_permutation_le.
             now apply Permutation_sym.
        * unfold R.aggregate. apply join_values_permutation_le.
          now apply Permutation_sym.
    - unfold R.aggregate, R.update_map, R.lookup_map. cbn.
      rewrite ML.lookup_update_other by exact Hneq.
      apply Haggregate.
  Qed.

  Lemma local_sides_update_below :
    forall upper st source target next,
      local_sides_below upper st ->
      D.leq next (upper target) = true ->
      local_sides_below upper
        (R.with_local_sides st
          (R.update_map (R.local_sides st) source target next)).
  Proof.
    intros upper st source target next Hlocal Hnext
      observed_source observed_target value Hlookup.
    cbn in Hlookup.
    destruct (V.eq_dec observed_source source) as [-> | Hsource].
    - destruct (V.eq_dec observed_target target) as [-> | Htarget].
      + rewrite Total.Total.lookup_update_map_same in Hlookup.
        inversion Hlookup; subst. exact Hnext.
      + rewrite Total.Accounting.lookup_update_map_other_inner in Hlookup
          by exact Htarget.
        eapply Hlocal; exact Hlookup.
    - rewrite Total.Accounting.lookup_update_map_other_outer in Hlookup
        by exact Hsource.
      eapply Hlocal; exact Hlookup.
  Qed.

  Lemma accumulated_side_input_below :
    forall upper st source target raw,
      local_sides_below upper st ->
      D.leq raw (upper target) = true ->
      D.leq (R.accumulated_side_input st source target raw)
        (upper target) = true.
  Proof.
    intros upper st source target raw Hlocal Hraw.
    unfold R.accumulated_side_input.
    destruct (M.lookup (R.lookup_map (R.local_sides st) source) target)
      as [previous |] eqn:Hlookup.
    - apply DL.join_least; [eapply Hlocal; exact Hlookup |exact Hraw].
    - exact Hraw.
  Qed.

  Lemma state_below_observe :
    forall upper st target next entry,
      state_below upper st ->
      R.observe st target = (next, entry) ->
      state_below upper next.
  Proof.
    intros upper st target next entry Hbelow Hobserve.
    destruct Hbelow as [Hsigma Haggregate Hlocal]. constructor.
    - intros observed. rewrite (@Total.Payment.sigma_value_observe
        st target next entry observed Hobserve). apply Hsigma.
    - intros observed. rewrite (@Total.ExitReady.aggregate_observe
        st target next entry observed Hobserve). apply Haggregate.
    - intros source observed value Hlookup.
      unfold R.observe in Hobserve.
      destruct (R.Ranking.observe (R.ranking st) target);
        inversion Hobserve; subst. exact (Hlocal source observed value Hlookup).
  Qed.

  Lemma state_below_enqueue_handle :
    forall upper st entry,
      state_below upper st ->
      state_below upper (R.enqueue_handle st entry).
  Proof.
    intros upper st entry [Hsigma Haggregate Hlocal].
    constructor; assumption.
  Qed.

  Lemma state_below_with_queue :
    forall upper st queue,
      state_below upper st ->
      state_below upper (R.with_queue st queue).
  Proof.
    intros upper st queue [Hsigma Haggregate Hlocal].
    constructor; assumption.
  Qed.

  Lemma state_below_with_started :
    forall upper st started,
      state_below upper st ->
      state_below upper (R.with_started st started).
  Proof.
    intros upper st started [Hsigma Haggregate Hlocal].
    constructor; assumption.
  Qed.

  Lemma state_below_materialize :
    forall upper st target,
      state_below upper st ->
      state_below upper (R.materialize st target).
  Proof.
    intros upper st target [Hsigma Haggregate Hlocal]. constructor.
    - intros observed. rewrite Total.Payment.sigma_value_materialize.
      apply Hsigma.
    - intros observed. rewrite Total.ExitReady.aggregate_materialize.
      apply Haggregate.
    - intros source observed value Hlookup.
      unfold R.materialize in Hlookup.
      destruct (R.is_materialized st target); cbn in Hlookup;
        eapply Hlocal; exact Hlookup.
  Qed.

  Lemma state_below_start_evaluation :
    forall upper st owner,
      state_below upper st ->
      state_below upper (R.start_evaluation st owner).
  Proof.
    intros upper st owner [Hsigma Haggregate Hlocal]. constructor.
    - intros observed. rewrite Total.Payment.sigma_value_start_evaluation.
      apply Hsigma.
    - intros observed. rewrite Total.ExitReady.aggregate_start_evaluation.
      apply Haggregate.
    - intros source target value Hlookup.
      unfold R.start_evaluation, R.reset_local_sides in Hlookup. cbn in Hlookup.
      destruct (V.eq_dec source owner) as [-> | Hneq].
      + unfold R.lookup_map in Hlookup. cbn in Hlookup.
        rewrite ML.lookup_update_same, ML.lookup_empty in Hlookup.
        discriminate.
      + unfold R.lookup_map in Hlookup. cbn in Hlookup.
        rewrite ML.lookup_update_other in Hlookup by exact Hneq.
        unfold R.materialize in Hlookup.
        destruct (R.is_materialized st owner); cbn in Hlookup;
          eapply Hlocal; exact Hlookup.
  Qed.

  Lemma state_below_get_ready :
    forall upper st owner target,
      state_below upper st ->
      state_below upper (R.get_ready_state st owner target).
  Proof.
    intros upper st owner target [Hsigma Haggregate Hlocal]. constructor.
    - intros observed. rewrite Total.Payment.sigma_value_get_ready.
      apply Hsigma.
    - intros observed. rewrite Total.ExitReady.aggregate_get_ready.
      apply Haggregate.
    - intros source observed value Hlookup.
      unfold R.get_ready_state, R.add_reader, R.promote_controlled in Hlookup.
      destruct (Nat.ltb (R.handle_rank owner) (R.handle_rank target));
        unfold R.materialize in Hlookup;
        destruct (R.is_materialized _ _); cbn in Hlookup;
        eapply Hlocal; exact Hlookup.
  Qed.

  Lemma state_below_side_ready :
    forall upper st source target raw,
      state_below upper st ->
      D.leq raw (upper (R.handle_variable target)) = true ->
      state_below upper (R.side_ready_state st source target raw).
  Proof.
    intros upper st source target raw [Hsigma Haggregate Hlocal] Hraw.
    pose proof (@accumulated_side_input_below upper st
      (R.handle_variable source) (R.handle_variable target) raw
      Hlocal Hraw) as Hinput.
    pose proof (@stored_contribution_below upper st
      (R.handle_variable source) (R.handle_variable target) Haggregate)
      as Hold.
    pose proof (@UBL.update_preserves_upper_bound true
      (R.handle_variable target)
      (R.stored_side_phase st (R.handle_variable source)
        (R.handle_variable target))
      (R.stored_contribution st (R.handle_variable source)
        (R.handle_variable target))
      (R.accumulated_side_input st (R.handle_variable source)
        (R.handle_variable target) raw)
      (upper (R.handle_variable target)) Hold Hinput) as Hupdated.
    unfold R.side_ready_state, R.record_side_payload.
    destruct (U.update true (R.handle_variable target)
      (R.stored_side_phase st (R.handle_variable source)
        (R.handle_variable target))
      (R.stored_contribution st (R.handle_variable source)
        (R.handle_variable target))
      (R.accumulated_side_input st (R.handle_variable source)
        (R.handle_variable target) raw)) as [phase next] eqn:Hupdate.
    cbn in Hupdated.
    assert (Haggregate_next : aggregates_below upper
      (R.with_contributions st
        (R.update_map (R.contributions st) (R.handle_variable target)
          (R.handle_variable source) next))).
    { eapply aggregate_update_below; [exact Haggregate |exact Hupdated]. }
    assert (Hlocal_next : local_sides_below upper
      (R.with_local_sides st
        (R.update_map (R.local_sides st) (R.handle_variable source)
          (R.handle_variable target)
          (R.accumulated_side_input st (R.handle_variable source)
            (R.handle_variable target) raw)))).
    { eapply local_sides_update_below; [exact Hlocal |exact Hinput]. }
    destruct (Nat.ltb (R.handle_rank target) (R.handle_rank source));
      constructor; cbn; assumption.
  Qed.

  Lemma local_sides_set_value :
    forall st owner direct,
      R.local_sides (R.set_value st owner direct) = R.local_sides st.
  Proof.
    intros st owner direct. unfold R.set_value.
    destruct (R.equivalent
      (D.join direct (R.aggregate st owner)) (R.sigma_value st owner));
      [reflexivity |].
    destruct (S.mem owner (R.controlled st));
      [|unfold R.write_changed_value; cbn;
         now rewrite Total.Total.local_sides_enqueue_all].
    destruct (U.update false owner (R.stored_phase st owner)
      (R.sigma_value st owner) (D.join direct (R.aggregate st owner)))
      as [phase value]. cbn.
    destruct (R.equivalent value (R.sigma_value st owner));
      [reflexivity |unfold R.write_changed_value; cbn;
         now rewrite Total.Total.local_sides_enqueue_all].
  Qed.

  Lemma state_below_set_value :
    forall upper st owner direct,
      state_below upper st ->
      D.leq direct (upper owner) = true ->
      state_below upper (R.set_value st owner direct).
  Proof.
    intros upper st owner direct [Hsigma Haggregate Hlocal] Hdirect.
    assert (Hcandidate :
      D.leq (D.join direct (R.aggregate st owner)) (upper owner) = true).
    { apply DL.join_least; [exact Hdirect |apply Haggregate]. }
    constructor.
    - intros observed. destruct (V.eq_dec observed owner) as [-> | Hneq].
      + unfold R.set_value.
        destruct (R.equivalent
          (D.join direct (R.aggregate st owner)) (R.sigma_value st owner));
          [apply Hsigma |].
        destruct (S.mem owner (R.controlled st)).
        * destruct (U.update false owner (R.stored_phase st owner)
            (R.sigma_value st owner)
            (D.join direct (R.aggregate st owner)))
            as [phase value] eqn:Hupdate. cbn.
          pose proof (@UBL.update_preserves_upper_bound false owner
            (R.stored_phase st owner) (R.sigma_value st owner)
            (D.join direct (R.aggregate st owner)) (upper owner)
            (Hsigma owner) Hcandidate) as Hvalue.
          rewrite Hupdate in Hvalue. cbn in Hvalue.
          destruct (R.equivalent value (R.sigma_value st owner));
            [apply Hsigma |].
          rewrite Total.Accounting.sigma_value_write_changed_same.
          exact Hvalue.
        * rewrite Total.Accounting.sigma_value_write_changed_same.
          exact Hcandidate.
      + rewrite Total.Payment.sigma_value_set_value_other by exact Hneq.
        apply Hsigma.
    - intros target. rewrite Total.ExitReady.aggregate_set_value.
      apply Haggregate.
    - intros source target value Hlookup.
      rewrite local_sides_set_value in Hlookup.
      eapply Hlocal; exact Hlookup.
  Qed.


End Make.
