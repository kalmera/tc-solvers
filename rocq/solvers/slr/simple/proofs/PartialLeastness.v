From Stdlib Require Import List Bool.
From TcSolvers Require Import common.Assumptions common.PartialBounds common.FiniteHeight
  solvers.slr.common.DiscoveryOrderLaws
  solvers.slr.simple.proofs.LeastSolutionProof.
Import ListNotations.
Set Implicit Arguments.

(** Comparison with arbitrary partial post-solutions. The numerical primitive
    bounds are reused from the legacy proof; its fixed-support and
    source-strictness theorems are not premises of this comparison. *)
Module Make (V : VAR) (D : DOMAIN) (U : UPDATE V D)
  (S : SET V) (M : MAP V) (Rk : DISCOVERY_ORDER V)
  (RL : STABLE_DISCOVERY_ORDER_LAWS V Rk)
  (RF : FINITE_DISCOVERY_ORDER_LAWS V Rk RL)
  (DL : DOMAIN_LAWS D) (UL : UPDATE_LAWS V D U)
  (UBL : UPPER_BOUND_UPDATE_LAWS V D U)
  (SL : SET_LAWS V S) (ML : MAP_LAWS V M).
Module L := LeastSolutionProof.Make V D U S M Rk RL RF DL UL UBL SL ML.
Module R := L.R.
Module Sem.
  Include L.Total.Sem.ConstraintSemantics.
  Definition step := L.Total.Sem.step.
  Definition steps := L.Total.Sem.steps.
  Definition terminal_config := L.Total.Sem.terminal_config.
End Sem.
Module Bounds.
  Include PartialBounds.Make V D R.ConstraintSystem L.Total.Sem.ConstraintSemantics DL.
End Bounds.
Module Spec := L.Total.PartialSpec.
Include Spec.

Definition upper_value := Sem.default_value.
Definition safe_rhs upper owner body := exists value,
  upper owner = Some value /\ Bounds.bounded_rhs upper value body.

Lemma upper_lookup upper x value : upper x = Some value -> upper_value upper x = value.
Proof. intro H; unfold upper_value, Sem.default_value, Sem.Observation.default_value; now rewrite H. Qed.
Arguments upper_lookup {upper x value} _.
Lemma safe_owner upper owner body : safe_rhs upper owner body -> Sem.defined upper owner.
Proof. intros [value [H _]]; exists value; exact H. Qed.
Lemma safe_ret upper owner direct : safe_rhs upper owner (R.ConstraintSystem.Ret direct) ->
  D.leq direct (upper_value upper owner) = true.
Proof. intros [value [Hlookup Hcode]]; rewrite (upper_lookup Hlookup); inversion Hcode; assumption. Qed.
Lemma safe_get upper owner target next : safe_rhs upper owner (R.ConstraintSystem.Get target next) ->
  Sem.defined upper target /\ forall value, D.leq value (upper_value upper target) = true -> safe_rhs upper owner (next value).
Proof.
  intros [owner_value [Howner Hcode]];
    inversion Hcode as [|y k candidate Htarget Hnext| |]; subst.
  split; [exists candidate; exact Htarget |].
  intros value Hvalue; exists owner_value; split; [exact Howner |].
  apply Hnext; now rewrite <- (upper_lookup Htarget).
Qed.
Lemma safe_side upper owner target raw next : safe_rhs upper owner (R.ConstraintSystem.Side target raw next) ->
  Sem.defined upper target /\ D.leq raw (upper_value upper target) = true /\ safe_rhs upper owner next.
Proof.
  intros [owner_value [Howner Hcode]];
    inversion Hcode as [| |y v k candidate Htarget Hraw Hnext|]; subst.
  split; [exists candidate; exact Htarget |].
  split; [now rewrite (upper_lookup Htarget) |exists owner_value; auto].
Qed.
Lemma safe_spawn upper owner target next : safe_rhs upper owner (R.ConstraintSystem.Spawn target next) ->
  Sem.defined upper target /\ safe_rhs upper owner next.
Proof. intros [owner_value [Howner Hcode]]; inversion Hcode; subst; split; [assumption |eexists; eauto]. Qed.
Lemma initial_safe tf roots upper owner : L.Total.PartialSpec.monotonic_system tf ->
  Sem.post_solution tf roots upper -> Sem.defined upper owner -> safe_rhs upper owner (tf owner).
Proof.
  intros Hmono Hpost [value Hlookup]; exists value; split; [exact Hlookup |].
  eapply Bounds.post_solution_code; [exact Hpost |exact Hlookup |exact (proj1 (Hmono owner)) |exact (proj2 (Hmono owner))].
Qed.

(** Only structures that can materialize or schedule an owner are needed for
    domain comparison. Rank policies may observe additional rank entries. *)
Record state_domain upper st : Prop := {
  sigma_domain : forall x value, M.lookup (R.sigma st) x = Some value -> Sem.defined upper x;
  queue_domain : forall entry, In entry (R.queue st) -> Sem.defined upper (R.handle_variable entry);
  readers_domain : forall target owner, S.mem owner (R.lookup_set (R.readers st) target) = true -> Sem.defined upper owner
}.
Lemma domain_layout upper before after : R.sigma after = R.sigma before ->
  R.queue after = R.queue before -> R.readers after = R.readers before ->
  state_domain upper before -> state_domain upper after.
Proof. intros Hs Hq Hr [Hs' Hq' Hr']; constructor; intros; rewrite ?Hs, ?Hq, ?Hr in *; eauto. Qed.
Lemma domain_empty upper : state_domain upper R.empty_state.
Proof.
  constructor; cbn; intros.
  - rewrite ML.lookup_empty in H; discriminate.
  - contradiction.
  - unfold R.lookup_set in H; rewrite ML.lookup_empty, SL.empty_spec in H; discriminate.
Qed.
Lemma domain_observe upper st target next entry : state_domain upper st ->
  R.observe st target = (next,entry) -> state_domain upper next.
Proof.
  intros Hdomain Hobs; unfold R.observe in Hobs; destruct (Rk.observe (R.ranking st) target);
    inversion Hobs; subst; eapply domain_layout with (before := st); try reflexivity; exact Hdomain.
Qed.
Lemma domain_queue upper st queue : state_domain upper st ->
  (forall entry, In entry queue -> Sem.defined upper (R.handle_variable entry)) -> state_domain upper (R.with_queue st queue).
Proof. intros [Hs Hq Hr] Hqueue; constructor; assumption. Qed.
Lemma domain_enqueue_handle upper st entry : state_domain upper st -> Sem.defined upper (R.handle_variable entry) ->
  state_domain upper (R.enqueue_handle st entry).
Proof.
  intros Hdomain Hentry; apply domain_queue; [exact Hdomain |].
  intros observed Hin; apply L.Total.queue_insert_members in Hin; destruct Hin as [-> |Hin];
    [exact Hentry |eapply queue_domain; eauto].
Qed.
Lemma domain_enqueue upper st target : state_domain upper st -> Sem.defined upper target -> state_domain upper (R.enqueue st target).
Proof.
  intros Hdomain Htarget; unfold R.enqueue; destruct (R.observe st target) as [next entry] eqn:Hobs.
  apply domain_enqueue_handle; [eapply domain_observe; eauto |].
  rewrite (@L.Total.observed_handle_variable st target next entry Hobs); exact Htarget.
Qed.
Lemma domain_enqueue_all upper st targets : state_domain upper st -> Forall (Sem.defined upper) targets ->
  state_domain upper (R.enqueue_all st targets).
Proof. intros Hdomain Htargets; revert st Hdomain; induction Htargets; cbn; intros; auto using domain_enqueue. Qed.
Lemma domain_sigma_update upper st target value : state_domain upper st -> Sem.defined upper target ->
  state_domain upper (R.with_sigma st (M.update (R.sigma st) target value)).
Proof.
  intros [Hs Hq Hr] Htarget; constructor; try assumption.
  intros observed old Hlookup; destruct (V.eq_dec observed target) as [-> |Hneq]; [exact Htarget |].
  cbn in Hlookup; rewrite ML.lookup_update_other in Hlookup by exact Hneq; eapply Hs; exact Hlookup.
Qed.
Lemma domain_materialize upper st target : state_domain upper st -> Sem.defined upper target ->
  state_domain upper (R.materialize st target).
Proof. unfold R.materialize; destruct R.is_materialized; auto using domain_sigma_update. Qed.
Lemma domain_readers_update upper st target owners : state_domain upper st ->
  (forall owner, S.mem owner owners = true -> Sem.defined upper owner) ->
  state_domain upper (R.with_readers st (M.update (R.readers st) target owners)).
Proof.
  intros [Hs Hq Hr] Howners; constructor; try assumption.
  intros observed owner Hmem; unfold R.lookup_set in Hmem; cbn in Hmem.
  destruct (V.eq_dec observed target) as [-> |Hneq].
  - rewrite ML.lookup_update_same in Hmem; apply Howners; exact Hmem.
  - rewrite ML.lookup_update_other in Hmem by exact Hneq; eapply Hr; exact Hmem.
Qed.
Lemma domain_add_reader upper st target owner : state_domain upper st -> Sem.defined upper owner ->
  state_domain upper (R.add_reader st target owner).
Proof.
  intros Hdomain Howner; apply domain_readers_update; [exact Hdomain |].
  intros observed Hmem; apply SL.add_spec in Hmem; destruct Hmem as [-> |Hmem]; [exact Howner |eapply readers_domain; eauto].
Qed.
Lemma domain_get_ready upper st owner target : state_domain upper st -> Sem.defined upper (R.handle_variable owner) ->
  Sem.defined upper (R.handle_variable target) -> state_domain upper (R.get_ready_state st owner target).
Proof.
  intros Hdomain Howner Htarget; unfold R.get_ready_state; apply domain_materialize; [|exact Htarget].
  apply domain_add_reader; [|exact Howner].
  destruct (Nat.ltb (R.handle_rank owner) (R.handle_rank target));
    eapply domain_layout with (before := st); try reflexivity; exact Hdomain.
Qed.
Lemma domain_start upper st owner : state_domain upper st -> Sem.defined upper owner -> state_domain upper (R.start_evaluation st owner).
Proof.
  intros Hdomain Howner; unfold R.start_evaluation;
    eapply domain_layout with (before := R.materialize st owner); try reflexivity.
  apply domain_materialize; assumption.
Qed.
Lemma domain_side_ready upper st owner target raw : state_domain upper st -> state_domain upper (R.side_ready_state st owner target raw).
Proof.
  intro Hdomain; unfold R.side_ready_state, R.record_side_payload;
    destruct (Nat.ltb (R.handle_rank target) (R.handle_rank owner));
    eapply domain_layout with (before := st); try reflexivity; exact Hdomain.
Qed.
Lemma domain_write_changed upper st owner value : state_domain upper st -> Sem.defined upper owner ->
  state_domain upper (R.write_changed_value st owner value).
Proof.
  intros Hdomain Howner; unfold R.write_changed_value; apply domain_readers_update.
  - apply domain_enqueue_all; [apply domain_sigma_update; assumption |].
    apply Forall_forall; intros target Hin; apply SL.mem_spec in Hin; eapply readers_domain; eauto.
  - intros target Hmem; rewrite SL.empty_spec in Hmem; discriminate.
Qed.
Lemma domain_set_value upper st owner direct : state_domain upper st -> Sem.defined upper owner ->
  state_domain upper (R.set_value st owner direct).
Proof.
  intros Hdomain Howner; unfold R.set_value.
  destruct (R.equivalent _ _); [exact Hdomain |].
  destruct (S.mem owner (R.controlled st)); [|apply domain_write_changed; assumption].
  destruct (U.update false owner _ _ _) as [phase value]; cbn.
  destruct (R.equivalent _ _).
  - eapply domain_layout with (before := st); try reflexivity; exact Hdomain.
  - apply domain_write_changed; [|exact Howner].
    eapply domain_layout with (before := st); try reflexivity; exact Hdomain.
Qed.

Fixpoint continuation_safe upper k : Prop :=
  match k with
  | R.KLoop => True
  | R.KSeedLoop roots => Forall (Sem.defined upper) roots
  | R.KSolveOneLoop owner rest => Sem.defined upper (R.handle_variable owner) /\ continuation_safe upper rest
  | R.KAfterGet owner target next rest =>
      safe_rhs upper (R.handle_variable owner) (R.ConstraintSystem.Get (R.handle_variable target) next) /\
      continuation_safe upper rest
  | R.KAfterSide owner next rest | R.KAfterSpawn owner next rest =>
      safe_rhs upper (R.handle_variable owner) next /\ continuation_safe upper rest
  end.
Definition control_safe upper ctrl :=
  match ctrl with
  | R.RunLoop => True
  | R.RunSeeds roots | R.RunSeedLoop roots => Forall (Sem.defined upper) roots
  | R.RunSolveOne owner rest | R.RunSolveOneLoop owner rest =>
      Sem.defined upper (R.handle_variable owner) /\ continuation_safe upper rest
  | R.RunRhs owner body rest => safe_rhs upper (R.handle_variable owner) body /\ continuation_safe upper rest
  | R.AfterGet owner target next rest =>
      safe_rhs upper (R.handle_variable owner) (R.ConstraintSystem.Get (R.handle_variable target) next) /\
      continuation_safe upper rest
  | R.AfterSide owner next rest | R.AfterSpawn owner next rest =>
      safe_rhs upper (R.handle_variable owner) next /\ continuation_safe upper rest
  end.
Lemma continue_safe upper k : continuation_safe upper k -> control_safe upper (R.continue k).
Proof. destruct k; auto. Qed.
Lemma safe_get_continue upper owner target next value :
  safe_rhs upper owner (R.ConstraintSystem.Get target next) ->
  D.leq value (upper_value upper target) = true -> safe_rhs upper owner (next value).
Proof. intros H Hvalue; exact (proj2 (safe_get H) value Hvalue). Qed.
Lemma safe_side_continue upper owner target raw next :
  safe_rhs upper owner (R.ConstraintSystem.Side target raw next) -> safe_rhs upper owner next.
Proof. intro H; exact (proj2 (proj2 (safe_side H))). Qed.
Lemma safe_spawn_continue upper owner target next :
  safe_rhs upper owner (R.ConstraintSystem.Spawn target next) -> safe_rhs upper owner next.
Proof. intro H; exact (proj2 (safe_spawn H)). Qed.
Lemma safe_get_target upper owner target next :
  safe_rhs upper owner (R.ConstraintSystem.Get target next) -> Sem.defined upper target.
Proof. intro H; exact (proj1 (safe_get H)). Qed.
Lemma safe_side_target upper owner target raw next :
  safe_rhs upper owner (R.ConstraintSystem.Side target raw next) -> Sem.defined upper target.
Proof. intro H; exact (proj1 (safe_side H)). Qed.
Lemma safe_spawn_target upper owner target next :
  safe_rhs upper owner (R.ConstraintSystem.Spawn target next) -> Sem.defined upper target.
Proof. intro H; exact (proj1 (safe_spawn H)). Qed.
Lemma safe_side_value upper owner target raw next :
  safe_rhs upper owner (R.ConstraintSystem.Side target raw next) -> D.leq raw (upper_value upper target) = true.
Proof. intro H; exact (proj1 (proj2 (safe_side H))). Qed.
Lemma domain_popped upper st entry rest : state_domain upper st -> R.queue_pop (R.queue st) = Some (entry,rest) ->
  Sem.defined upper (R.handle_variable entry).
Proof.
  intros Hdomain Hpop; destruct (R.queue st) as [|head tail] eqn:Hq; cbn in Hpop; [discriminate |].
  inversion Hpop; subst; eapply queue_domain; [exact Hdomain |rewrite Hq; left; reflexivity].
Qed.

(** The numeric and residual-code parts are preserved together: the current
    bound justifies the value supplied to each read continuation. *)
Theorem numeric_control_step tf roots upper before after :
  L.Total.PartialSpec.monotonic_system tf -> Sem.post_solution tf roots upper ->
  state_domain upper (R.cfg_state before) ->
  L.state_below (upper_value upper) (R.cfg_state before) -> control_safe upper (R.cfg_control before) ->
  Sem.step tf before after ->
  L.state_below (upper_value upper) (R.cfg_state after) /\ control_safe upper (R.cfg_control after).
Proof.
  intros Hmonotone Hpost Hdomain Hstate_below Hcontrol_below Hstep.
  destruct before as [st control].
  unfold Sem.step, L.Total.Sem.step in Hstep; cbn in Hstep.
    destruct control; cbn in Hstep;
      repeat match type of Hstep with
      | context [match ?subject with _ => _ end] =>
          destruct subject eqn:?Hcase
      | context [if ?condition then _ else _] =>
          destruct condition eqn:?Hcase
      end;
      try discriminate; inversion Hstep; subst; clear Hstep;
      cbn in Hcontrol_below, Hdomain, Hstate_below |- *.
    - pose proof (@domain_popped upper st h w Hdomain Hcase) as Howner.
      split; [now apply L.state_below_with_queue |].
      cbn. now split.
    - split; [exact Hstate_below |exact I].
    - inversion Hcontrol_below; subst; split; [eapply L.state_below_observe; eauto |assumption].
    - inversion Hcontrol_below as [|? ? Hroot Hrest]; subst.
      pose proof (@L.Total.observed_handle_variable st t s h Hcase0)
        as Hvariable.
      split; [eapply L.state_below_observe; eauto |].
      cbn. rewrite Hvariable. now split.
    - pose proof (@domain_popped upper st h w Hdomain Hcase) as Howner.
      split; [now apply L.state_below_with_queue |].
      cbn. now split.
    - split; [exact Hstate_below |exact Hcontrol_below].
    - destruct Hcontrol_below as [Howner Hk]. split.
      + apply L.state_below_with_started, L.state_below_start_evaluation.
        exact Hstate_below.
      + cbn. split.
        * eapply initial_safe; eauto.
        * exact Hk.
    - split; [now apply L.state_below_with_queue |exact Hcontrol_below].
    - pose proof (@domain_popped upper st h0 w Hdomain Hcase0) as Hnext.
      destruct Hcontrol_below as [Howner Hk].
      split; [now apply L.state_below_with_queue |].
      cbn. split; [exact Hnext |]. now split.
    - split; [exact Hstate_below |].
      apply continue_safe. exact (proj2 Hcontrol_below).
    - destruct Hcontrol_below as [Hrhs Hk]. split.
      + apply L.state_below_set_value; [exact Hstate_below |].
        eapply safe_ret; eauto.
      + cbn. split.
        * eapply safe_owner; exact Hrhs.
        * exact Hk.
    - destruct Hcontrol_below as [Hrhs Hk].
      assert (Hobserved : L.state_below (upper_value upper) s)
        by (eapply L.state_below_observe; eauto).
      assert (Hready : L.state_below (upper_value upper) (R.get_ready_state s h h0))
        by (now apply L.state_below_get_ready).
      split; [exact Hready |]. cbn. split.
      + eapply safe_get_continue with (target := t); [exact Hrhs |].
        exact (L.state_sigma_below Hready t).
      + exact Hk.
    - destruct Hcontrol_below as [Hrhs Hk].
      pose proof (@L.Total.observed_handle_variable st t s h0 Hcase0)
        as Hvariable.
      split; [eapply L.state_below_observe; eauto |].
      cbn. split.
      + rewrite Hvariable.
        eapply safe_get_target; exact Hrhs.
      + rewrite Hvariable. split; assumption.
    - destruct Hcontrol_below as [Hrhs Hk].
      assert (Hobserved : L.state_below (upper_value upper) s)
        by (eapply L.state_below_observe; eauto).
      assert (Henqueued : L.state_below (upper_value upper) (R.enqueue_handle s h0))
        by (now apply L.state_below_enqueue_handle).
      assert (Hready : L.state_below (upper_value upper)
        (R.get_ready_state (R.enqueue_handle s h0) h h0))
        by (now apply L.state_below_get_ready).
      split; [exact Hready |]. cbn. split.
      + eapply safe_get_continue with (target := t); [exact Hrhs |].
        exact (L.state_sigma_below Hready t).
      + exact Hk.
    - destruct Hcontrol_below as [Hrhs Hk].
      pose proof (@L.Total.observed_handle_variable st t s h0 Hcase0)
        as Hvariable.
      assert (Hobserved : L.state_below (upper_value upper) s)
        by (eapply L.state_below_observe; eauto).
      assert (Hraw : D.leq t0 (upper_value upper t) = true)
        by (eapply safe_side_value; eauto).
      assert (Hready : L.state_below (upper_value upper) (R.side_ready_state s h h0 t0)).
      { apply L.state_below_side_ready; [exact Hobserved |].
        now rewrite Hvariable. }
      assert (Hnext : safe_rhs upper
        (R.handle_variable h) r0)
        by (now apply safe_side_continue with (target := t) (raw := t0)).
      split; [exact Hready |]. cbn. split.
      + rewrite Hvariable.
        eapply safe_side_target; exact Hrhs.
      + now split.
    - destruct Hcontrol_below as [Hrhs Hk].
      pose proof (@L.Total.observed_handle_variable st t s h0 Hcase0)
        as Hvariable.
      assert (Hobserved : L.state_below (upper_value upper) s)
        by (eapply L.state_below_observe; eauto).
      assert (Hraw : D.leq t0 (upper_value upper t) = true)
        by (eapply safe_side_value; eauto).
      assert (Hready : L.state_below (upper_value upper) (R.side_ready_state s h h0 t0)).
      { apply L.state_below_side_ready; [exact Hobserved |].
        now rewrite Hvariable. }
      split; [now apply L.state_below_enqueue_handle |].
      cbn. split.
      + now apply safe_side_continue with (target := t) (raw := t0).
      + exact Hk.
    - destruct Hcontrol_below as [Hrhs Hk].
      pose proof (@L.Total.observed_handle_variable st t s h0 Hcase0)
        as Hvariable.
      assert (Hobserved : L.state_below (upper_value upper) s)
        by (eapply L.state_below_observe; eauto).
      assert (Hraw : D.leq t0 (upper_value upper t) = true)
        by (eapply safe_side_value; eauto).
      assert (Hready : L.state_below (upper_value upper) (R.side_ready_state s h h0 t0)).
      { apply L.state_below_side_ready; [exact Hobserved |].
        now rewrite Hvariable. }
      split; [exact Hready |]. cbn. split.
      + now apply safe_side_continue with (target := t) (raw := t0).
      + exact Hk.
    - destruct Hcontrol_below as [Hrhs Hk]. split.
      + eapply L.state_below_observe; eauto.
      + cbn. split.
        * now apply safe_spawn_continue with (target := t).
        * exact Hk.
    - destruct Hcontrol_below as [Hrhs Hk].
      pose proof (@L.Total.observed_handle_variable st t s h0 Hcase0)
        as Hvariable.
      assert (Hnext : safe_rhs upper
        (R.handle_variable h) r0)
        by (now apply safe_spawn_continue with (target := t)).
      split; [eapply L.state_below_observe; eauto |].
      cbn. split.
      + rewrite Hvariable.
        eapply safe_spawn_target; exact Hrhs.
      + now split.
    - destruct Hcontrol_below as [Hrhs Hk].
      assert (Hobserved : L.state_below (upper_value upper) s)
        by (eapply L.state_below_observe; eauto).
      split.
      + apply L.state_below_materialize, L.state_below_enqueue_handle.
        exact Hobserved.
      + cbn. split.
        * now apply safe_spawn_continue with (target := t).
        * exact Hk.
    - destruct Hcontrol_below as [Hrhs Hk].
      assert (Hready : L.state_below (upper_value upper) (R.get_ready_state st h h0))
        by (now apply L.state_below_get_ready).
      split; [exact Hready |]. cbn. split.
      + eapply safe_get_continue with (target := R.handle_variable h0);
          [exact Hrhs |].
        exact (L.state_sigma_below Hready (R.handle_variable h0)).
      + exact Hk.
    - split; [exact Hstate_below |exact Hcontrol_below].
    - split; [exact Hstate_below |exact Hcontrol_below].
Qed.

Lemma domain_pop upper st entry rest : state_domain upper st -> R.queue_pop (R.queue st) = Some (entry,rest) ->
  state_domain upper (R.with_queue st rest).
Proof.
  intros Hdomain Hpop; apply domain_queue; [exact Hdomain |].
  intros observed Hin; destruct (R.queue st) as [|head tail] eqn:Hq; cbn in Hpop; [discriminate |].
  inversion Hpop; subst; eapply queue_domain; [exact Hdomain |rewrite Hq; right; exact Hin].
Qed.
Theorem state_domain_step tf upper before after : state_domain upper (R.cfg_state before) ->
  control_safe upper (R.cfg_control before) -> Sem.step tf before after -> state_domain upper (R.cfg_state after).
Proof.
  intros Hdomain Hcontrol Hstep; destruct before as [st control]; unfold Sem.step, L.Total.Sem.step in Hstep; cbn in Hstep.
  destruct control; cbn in Hstep;
    repeat match type of Hstep with
    | context [match ?subject with _ => _ end] => destruct subject eqn:?Hcase
    | context [if ?condition then _ else _] => destruct condition eqn:?Hcase
    end;
    try discriminate; inversion Hstep; subst; clear Hstep; cbn in Hcontrol, Hdomain |- *.
  - eapply domain_pop; eauto.
  - exact Hdomain.
  - eapply domain_observe; eauto.
  - eapply domain_observe; eauto.
  - eapply domain_pop; eauto.
  - exact Hdomain.
  - destruct Hcontrol as [Howner Hk].
    eapply domain_layout with (before := R.start_evaluation st (R.handle_variable h)); try reflexivity.
    apply domain_start; assumption.
  - eapply domain_pop; eauto.
  - eapply domain_pop; eauto.
  - exact Hdomain.
  - apply domain_set_value; [exact Hdomain |].
    eapply safe_owner; exact (proj1 Hcontrol).
  - destruct Hcontrol as [Hrhs Hk].
    apply domain_get_ready; [eapply domain_observe; eauto |eapply safe_owner; exact Hrhs |].
    rewrite (@L.Total.observed_handle_variable st t s h0 Hcase0); eapply safe_get_target; exact Hrhs.
  - eapply domain_observe; eauto.
  - destruct Hcontrol as [Hrhs Hk].
    pose proof (@L.Total.observed_handle_variable st t s h0 Hcase0) as Hvar.
    apply domain_get_ready.
    + apply domain_enqueue_handle; [eapply domain_observe; eauto |rewrite Hvar; eapply safe_get_target; exact Hrhs].
    + eapply safe_owner; exact Hrhs.
    + rewrite Hvar; eapply safe_get_target; exact Hrhs.
  - apply domain_side_ready; eapply domain_observe; eauto.
  - apply domain_enqueue_handle.
    + apply domain_side_ready; eapply domain_observe; eauto.
    + rewrite (@L.Total.observed_handle_variable st t s h0 Hcase0); eapply safe_side_target; exact (proj1 Hcontrol).
  - apply domain_side_ready; eapply domain_observe; eauto.
  - eapply domain_observe; eauto.
  - eapply domain_observe; eauto.
  - pose proof (@L.Total.observed_handle_variable st t s h0 Hcase0) as Hvar.
    apply domain_materialize.
    + apply domain_enqueue_handle; [eapply domain_observe; eauto |rewrite Hvar; eapply safe_spawn_target; exact (proj1 Hcontrol)].
    + eapply safe_spawn_target; exact (proj1 Hcontrol).
  - apply domain_get_ready; [exact Hdomain |eapply safe_owner; exact (proj1 Hcontrol) |].
    eapply safe_get_target; exact (proj1 Hcontrol).
  - exact Hdomain.
  - exact Hdomain.
Qed.
Record comparison_invariant upper c : Prop := {
  comparison_numeric : L.state_below (upper_value upper) (R.cfg_state c);
  comparison_domain : state_domain upper (R.cfg_state c);
  comparison_code : control_safe upper (R.cfg_control c)
}.
Theorem reachable_comparison tf roots upper c : L.Total.PartialSpec.monotonic_system tf ->
  Sem.post_solution tf roots upper -> Sem.steps tf (R.initial_config roots) c -> comparison_invariant upper c.
Proof.
  intros Hmono Hpost Hpath.
  assert (Hinitial : comparison_invariant upper (R.initial_config roots)).
  { constructor; [apply L.empty_state_below |apply domain_empty |].
    apply Forall_forall; intros owner Hin; exact (proj1 Hpost owner Hin). }
  revert Hinitial; induction Hpath as [initial |first next last Hstep Htail IH]; intros Hbefore; [exact Hbefore |].
  apply IH.
  destruct (@numeric_control_step tf roots upper first next Hmono Hpost
    (comparison_domain Hbefore) (comparison_numeric Hbefore) (comparison_code Hbefore) Hstep) as [Hnumeric Hcode].
  constructor; [exact Hnumeric | |exact Hcode].
  eapply state_domain_step; [exact (comparison_domain Hbefore) |exact (comparison_code Hbefore) |exact Hstep].
Qed.

Theorem successful_run_below fuel tf roots final upper : L.Total.PartialSpec.monotonic_system tf ->
  Sem.post_solution tf roots upper -> R.solve_fuel fuel tf roots = Some final ->
  Sem.solution_le (L.Total.PartialSpec.state_valuation final) upper.
Proof.
  intros Hmono Hpost Hrun.
  destruct (@L.Total.successful_run_terminates_to fuel tf roots final Hrun) as [Hpath Hquiet].
  pose proof (@reachable_comparison tf roots upper (Sem.terminal_config final) Hmono Hpost Hpath) as Hinv.
  intros owner value Hlookup.
  change (M.lookup (R.sigma final) owner = Some value) in Hlookup.
  destruct (sigma_domain (comparison_domain Hinv) Hlookup) as [candidate Hcandidate].
  exists candidate; split; [exact Hcandidate |].
  pose proof (L.state_sigma_below (comparison_numeric Hinv) owner) as Hvalue.
  cbn [Sem.terminal_config L.Total.Sem.terminal_config R.cfg_state] in Hvalue.
  rewrite (upper_lookup Hcandidate) in Hvalue.
  unfold R.sigma_value in Hvalue; rewrite Hlookup in Hvalue; exact Hvalue.
Qed.
Theorem successful_run_least fuel tf roots final : L.Total.PartialSpec.monotonic_system tf ->
  R.solve_fuel fuel tf roots = Some final -> L.Total.PartialSpec.least_final_state tf roots final.
Proof.
  intros Hmono Hrun; split.
  - exact (@L.Total.solve_fuel_partial_correct fuel tf roots final Hrun).
  - intros upper Hpost; eapply successful_run_below; eauto.
Qed.
Theorem successful_values_least fuel tf roots values : L.Total.PartialSpec.monotonic_system tf ->
  R.solve_values_fuel fuel tf roots = Some values -> Sem.least_solution tf roots (fun x => M.lookup values x).
Proof.
  intros Hmono Hrun; unfold R.solve_values_fuel in Hrun.
  destruct (R.solve_fuel fuel tf roots) as [final |] eqn:Hfinal; [|discriminate].
  inversion Hrun; subst values; exact (@successful_run_least fuel tf roots final Hmono Hfinal).
Qed.
Theorem total_least_solution tf roots : Sem.finite_support tf roots -> L.Total.PartialSpec.monotonic_system tf ->
  exists fuel final, R.solve_fuel fuel tf roots = Some final /\ L.Total.PartialSpec.least_final_state tf roots final.
Proof.
  intros Hsupport Hmono.
  destruct (Sem.finite_support_constructor_witness Hsupport) as [finite _].
  destruct (@L.Total.sufficient_fuel tf roots finite) as [fuel [final Hrun]].
  exists fuel, final; split; [exact Hrun |exact (@successful_run_least fuel tf roots final Hmono Hrun)].
Qed.
End Make.
