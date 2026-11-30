From Stdlib Require Import List Bool.
From TcSolvers Require Import common.Assumptions common.PartialBounds common.FiniteHeight
  solvers.slr.common.DiscoveryOrderLaws solvers.slr.restarting.proofs.Proofs.
Import ListNotations.
Set Implicit Arguments.

(** Domain-and-value comparison for Restarting. Reference closure is supplied
    by the existing predicate-parameterized state and frame invariants. *)
Module Make (V : VAR) (D : DOMAIN) (U : UPDATE V D)
  (S : SET V) (M : MAP V) (Ranks : DISCOVERY_ORDER V)
  (Features : Restarting.FEATURES)
  (RL : STABLE_DISCOVERY_ORDER_LAWS V Ranks)
  (RF : FINITE_DISCOVERY_ORDER_LAWS V Ranks RL)
  (DL : DOMAIN_LAWS D) (UL : UPDATE_LAWS V D U)
  (UBL : UPPER_BOUND_UPDATE_LAWS V D U)
  (SL : SET_LAWS V S) (ML : MAP_LAWS V M).
Module B := Proofs.Make V D U S M Ranks Features RL RF DL UL SL ML.
Module R := B.R.
Module Sem := B.Sem.
Module Bounds.
  Include PartialBounds.Make V D R.ConstraintSystem B.Sem DL.
End Bounds.
Module Spec := B.PartialSpec.
Include Spec.
Import B.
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
Lemma initial_safe tf roots upper owner : B.PartialSpec.monotonic_system tf ->
  Sem.post_solution tf roots upper -> Sem.defined upper owner -> safe_rhs upper owner (tf owner).
Proof.
  intros Hmono Hpost [value Hlookup]; exists value; split; [exact Hlookup |].
  eapply Bounds.post_solution_code; [exact Hpost |exact Hlookup |exact (proj1 (Hmono owner)) |exact (proj2 (Hmono owner))].
Qed.


Lemma safe_numeric upper owner body : safe_rhs upper owner body -> B.bounded_rhs (upper_value upper) owner body.
Proof.
  intros [owner_value [Howner Hcode]]; induction Hcode.
  - constructor; now rewrite (upper_lookup Howner).
  - constructor; intros value Hvalue; apply H1; now rewrite <- (upper_lookup H).
  - constructor; [now rewrite (upper_lookup H) |exact IHHcode].
  - constructor; exact IHHcode.
Qed.

Definition code_ready upper (ctrl : R.control) tf :=
  match ctrl with
  | R.StartEpisode owner _ => B.bounded_rhs upper owner (tf owner)
  | R.RunDrain fr _ => B.bounded_rhs upper (R.frame_owner fr) (tf (R.frame_owner fr))
  | _ => True
  end.
Local Definition bound_write := B.bound_write UBL.update_preserves_upper_bound.
Local Definition bound_commit := B.bound_commit UBL.update_preserves_upper_bound.
Arguments bound_write {upper st fr target input next changed} _ _ _.
Arguments bound_commit {upper st fr direct next next_fr} _ _ _.
Theorem numeric_step tf upper before after : code_ready upper (R.cfg_control before) tf ->
  B.bounded_config upper before -> B.step tf before after -> B.bounded_config upper after.
Proof.
  intros Htf [Hst Hctrl] Hstep.
  destruct before as [st ctrl]; destruct ctrl as
    [|roots|roots|owner k|fr body k|fr direct pending k|fr direct k|fr k|k];
    unfold step, R.next_config in Hstep;
    cbn [R.cfg_state R.cfg_control code_ready bounded_control] in Htf, Hst, Hctrl |- *.
  all: cbn [R.cfg_state R.cfg_control] in Hstep.
  - destruct (R.queue_pop (R.queue st)) as [[owner rest]|]; try discriminate.
    inversion Hstep; subst after; split; cbn [R.cfg_state R.cfg_control bounded_control bounded_stack]; auto using bound_queue.
  - destruct roots as [|root roots].
    + inversion Hstep; subst after; split; cbn [R.cfg_state R.cfg_control bounded_control]; auto.
    + destruct (R.is_materialized (R.observe st root)); inversion Hstep; subst after;
        split; cbn [R.cfg_state R.cfg_control bounded_control bounded_stack]; auto using bound_observe.
  - destruct (R.queue_pop (R.queue st)) as [[owner rest]|]; inversion Hstep; subst after;
      split; cbn [R.cfg_state R.cfg_control bounded_control bounded_stack]; auto using bound_queue.
  - inversion Hstep; subst after; split.
    + apply bound_materialize; exact Hst.
    + cbn [R.cfg_state R.cfg_control bounded_control]; split; [apply bound_frame_fresh |].
      split; [exact Htf |exact Hctrl].
  - destruct Hctrl as [Hfr [Hcode Hk]]; destruct body as [direct |target next |target raw next |target next].
    + inversion Hstep; subst after; split; [exact Hst |].
      cbn [R.cfg_state R.cfg_control bounded_control]; split; [exact Hfr |split; [eapply bounded_ret; exact Hcode |exact Hk]].
    + pose proof (@bounded_get upper (R.frame_owner fr) target next Hcode) as Hnext.
      destruct (negb (R.is_materialized (R.observe st target) target) &&
        R.rank_lt (R.observe st target) (R.frame_owner fr) target)%bool.
      * inversion Hstep; subst after; split; [apply bound_observe; exact Hst |].
        cbn [R.cfg_state R.cfg_control bounded_control bounded_stack]; tauto.
      * set (st0 := if R.is_materialized (R.observe st target) target then R.observe st target
          else R.enqueue (R.observe st target) target) in *.
        assert (H0 : bounded_state upper st0) by
          (unfold st0; destruct (R.is_materialized (R.observe st target) target); auto using bound_observe, bound_enqueue).
        destruct (R.complete_get st0 fr target) as [[done next_fr] value] eqn:Hget.
        destruct (bound_get H0 Hfr Hget) as [Hdone [Hfr1 [Hvalue Howner]]].
        inversion Hstep; subst after; split; [exact Hdone |].
        cbn [R.cfg_state R.cfg_control bounded_control]; split; [exact Hfr1 |split; [rewrite Howner; apply Hnext; exact Hvalue |exact Hk]].
    + destruct (@bounded_side upper (R.frame_owner fr) target raw next Hcode) as [Hraw Hnext].
      unfold R.record_side_input in Hstep.
      set (input := R.accumulated_side_input fr target raw) in *.
      assert (Hinput : D.leq input (upper target) = true) by (apply bound_accumulated; auto).
      destruct (R.write_side_contribution (R.observe st target) (R.with_frame_side fr target input) target input)
        as [done changed] eqn:Hwrite.
      pose proof (bound_write (bound_observe target Hst) Hinput Hwrite) as Hdone.
      inversion Hstep; subst after; apply bound_continue_side; auto using bound_frame_side.
    + pose proof (@bounded_spawn upper (R.frame_owner fr) target next Hcode) as Hnext.
      destruct (R.is_materialized (R.observe st target) target); [|destruct (R.rank_lt (R.observe st target) (R.frame_owner fr) target)];
        inversion Hstep; subst after; split;
        cbn [R.cfg_state R.cfg_control bounded_control bounded_stack];
        auto using bound_observe, bound_enqueue, bound_materialize.
  - destruct Hctrl as [Hfr [Hdirect Hk]]; destruct pending as [|target pending].
    + inversion Hstep; subst after; split; [apply bound_publish; exact Hst |];
        cbn [R.cfg_state R.cfg_control bounded_control]; tauto.
    + destruct (S.mem target (R.frame_current_targets fr)).
      * inversion Hstep; subst after; split; [exact Hst |]; cbn [R.cfg_state R.cfg_control bounded_control]; tauto.
      * destruct (R.write_side_contribution st fr target D.bottom) as [done changed] eqn:Hwrite.
        pose proof (bound_write Hst (DL.bottom_least (upper target)) Hwrite) as Hdone.
        inversion Hstep; subst after; apply bound_continue_dead; auto.
  - destruct Hctrl as [Hfr [Hdirect Hk]].
    destruct (R.set_value st fr direct) as [done next_fr] eqn:Hset.
    destruct (bound_commit Hst Hdirect Hset) as [Hdone Hfr1].
    pose proof (@commit_owner st fr done next_fr (@commit_footprint st fr direct done next_fr Hset)) as Howner.
    inversion Hstep; subst after; split; [apply bound_requeue; exact Hdone |];
      cbn [R.cfg_state R.cfg_control bounded_control]; auto.
  - destruct Hctrl as [Hfr Hk].
    destruct (R.queue_peek (R.queue st)) as [next|].
    + destruct (V.eq_dec next (R.frame_owner fr)).
      * destruct (R.queue_pop (R.queue st)) as [[head rest]|]; try discriminate.
        inversion Hstep; subst after; split; [apply bound_queue; exact Hst |].
        cbn [R.cfg_state R.cfg_control bounded_control]; split; [apply bound_frame_fresh |].
        split; [exact Htf |exact Hk].
      * destruct (R.rank_lt st (R.frame_owner fr) next).
        -- destruct (R.queue_pop (R.queue st)) as [[head rest]|]; try discriminate.
           inversion Hstep; subst after; split; [apply bound_queue; exact Hst |].
           cbn [R.cfg_state R.cfg_control bounded_control bounded_stack]; tauto.
        -- inversion Hstep; subst after; split; [apply bound_close; exact Hst |]; cbn [R.cfg_state R.cfg_control bounded_control]; exact Hk.
    + inversion Hstep; subst after; split; [apply bound_close; exact Hst |]; cbn [R.cfg_state R.cfg_control bounded_control]; exact Hk.
  - destruct k as [|roots|fr target next k|fr next k|fr next k|fr direct pending k|fr k]; cbn in Hctrl.
    + inversion Hstep; subst after; split; cbn [R.cfg_state R.cfg_control bounded_control]; auto.
    + inversion Hstep; subst after; split; cbn [R.cfg_state R.cfg_control bounded_control]; auto.
    + destruct Hctrl as [Hfr [Hnext Hk]].
      destruct (R.complete_get st fr target) as [[done next_fr] value] eqn:Hget.
      destruct (bound_get Hst Hfr Hget) as [Hdone [Hfr1 [Hvalue Howner]]].
      inversion Hstep; subst after; split; [exact Hdone |]; cbn [R.cfg_state R.cfg_control bounded_control];
        split; [exact Hfr1 |split; [rewrite Howner; apply Hnext; exact Hvalue |exact Hk]].
    + inversion Hstep; subst after; split; cbn [R.cfg_state R.cfg_control bounded_control]; auto.
    + inversion Hstep; subst after; split; cbn [R.cfg_state R.cfg_control bounded_control]; auto.
    + inversion Hstep; subst after; split; cbn [R.cfg_state R.cfg_control bounded_control]; auto.
    + inversion Hstep; subst after; split; cbn [R.cfg_state R.cfg_control bounded_control]; auto.
Qed.

Fixpoint stack_safe upper k : Prop :=
  match k with
  | R.KLoop => True
  | R.KSeedLoop roots => Forall (Sem.defined upper) roots
  | R.KAfterGet fr target next rest =>
      B.frame_refs (Sem.defined upper) fr /\
      safe_rhs upper (R.frame_owner fr) (R.ConstraintSystem.Get target next) /\ stack_safe upper rest
  | R.KAfterSide fr next rest | R.KAfterSpawn fr next rest =>
      B.frame_refs (Sem.defined upper) fr /\ safe_rhs upper (R.frame_owner fr) next /\ stack_safe upper rest
  | R.KDead fr _ pending rest =>
      B.frame_refs (Sem.defined upper) fr /\ Forall (Sem.defined upper) pending /\ stack_safe upper rest
  | R.KDrain fr rest => B.frame_refs (Sem.defined upper) fr /\ stack_safe upper rest
  end.
Definition control_safe upper ctrl : Prop :=
  match ctrl with
  | R.RunLoop => True
  | R.RunSeeds roots | R.RunSeedLoop roots => Forall (Sem.defined upper) roots
  | R.StartEpisode owner k => Sem.defined upper owner /\ stack_safe upper k
  | R.RunRhs fr body k => B.frame_refs (Sem.defined upper) fr /\ safe_rhs upper (R.frame_owner fr) body /\ stack_safe upper k
  | R.RunDead fr _ pending k => B.frame_refs (Sem.defined upper) fr /\ Forall (Sem.defined upper) pending /\ stack_safe upper k
  | R.RunCommit fr _ k | R.RunDrain fr k => B.frame_refs (Sem.defined upper) fr /\ stack_safe upper k
  | R.Return k => stack_safe upper k
  end.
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

Lemma control_code_ready tf roots upper ctrl : B.PartialSpec.monotonic_system tf ->
  Sem.post_solution tf roots upper -> control_safe upper ctrl -> code_ready (upper_value upper) ctrl tf.
Proof.
  intros Hmono Hpost Hsafe; destruct ctrl; cbn [code_ready] in *; try exact I.
  - apply safe_numeric; eapply initial_safe; [exact Hmono |exact Hpost |exact (proj1 Hsafe)].
  - apply safe_numeric; eapply initial_safe; [exact Hmono |exact Hpost |exact (B.ref_owner (proj1 Hsafe))].
Qed.
Lemma references_pop P st owner rest : B.references P st -> R.queue_pop (R.queue st) = Some (owner,rest) ->
  B.references P (R.with_queue st rest) /\ P owner.
Proof.
  intros Hrefs Hpop; pose proof (B.refs_queue Hrefs) as Hq.
  destruct (R.queue st) as [|head tail]; cbn in Hpop; [discriminate |].
  inversion Hpop; subst; inversion Hq; subst; split; [apply B.references_queue; assumption |assumption].
Qed.
Lemma safe_after_get upper st fr target next next_fr value tail :
  B.bounded_state (upper_value upper) st -> B.bounded_frame (upper_value upper) fr ->
  R.complete_get st fr target = (next,next_fr,value) ->
  safe_rhs upper (R.frame_owner fr) (R.ConstraintSystem.Get target tail) ->
  safe_rhs upper (R.frame_owner next_fr) (tail value).
Proof.
  intros Hnum Hfr Hget Hsafe.
  destruct (B.bound_get Hnum Hfr Hget) as [Hnext [Hnextfr [Hvalue Howner]]].
  rewrite Howner; eapply safe_get_continue; eauto.
Qed.
Lemma safe_continue_side upper st fr target tail k changed :
  B.references (Sem.defined upper) st -> B.frame_refs (Sem.defined upper) fr ->
  Sem.defined upper target -> safe_rhs upper (R.frame_owner fr) tail -> stack_safe upper k ->
  B.references (Sem.defined upper) (R.cfg_state (R.continue_side st fr target tail k changed)) /\
  control_safe upper (R.cfg_control (R.continue_side st fr target tail k changed)).
Proof.
  intros Hr Hfr Htarget Hsafe Hk; unfold R.continue_side;
    destruct (orb _ _); [destruct (andb _ _) |]; cbn [R.cfg_state R.cfg_control control_safe stack_safe].
  - split; [exact Hr |exact (conj Htarget (conj Hfr (conj Hsafe Hk)))].
  - split; [apply B.references_enqueue; assumption |exact (conj Hfr (conj Hsafe Hk))].
  - split; [exact Hr |exact (conj Hfr (conj Hsafe Hk))].
Qed.
Lemma safe_continue_dead upper st fr direct target pending k changed :
  B.references (Sem.defined upper) st -> B.frame_refs (Sem.defined upper) fr ->
  Sem.defined upper target -> Forall (Sem.defined upper) pending -> stack_safe upper k ->
  B.references (Sem.defined upper) (R.cfg_state (R.continue_dead st fr direct target pending k changed)) /\
  control_safe upper (R.cfg_control (R.continue_dead st fr direct target pending k changed)).
Proof.
  intros Hr Hfr Htarget Hpending Hk; unfold R.continue_dead;
    destruct (orb _ _); [destruct (andb _ _) |]; cbn [R.cfg_state R.cfg_control control_safe stack_safe].
  - split; [exact Hr |exact (conj Htarget (conj Hfr (conj Hpending Hk)))].
  - split; [apply B.references_enqueue; assumption |exact (conj Hfr (conj Hpending Hk))].
  - split; [exact Hr |exact (conj Hfr (conj Hpending Hk))].
Qed.
(** Reference membership and residual-code safety are preserved together.
    Existing numerical bounds justify each actual read value. *)
Theorem references_code_step tf roots upper before after : B.PartialSpec.monotonic_system tf ->
  Sem.post_solution tf roots upper -> B.bounded_config (upper_value upper) before ->
  B.references (Sem.defined upper) (R.cfg_state before) -> control_safe upper (R.cfg_control before) ->
  B.step tf before after -> B.references (Sem.defined upper) (R.cfg_state after) /\ control_safe upper (R.cfg_control after).
Proof.
  intros Hmono Hpost [Hnum Hnumctrl] Hrefs Hsafe Hstep.
  destruct before as [st ctrl]; unfold B.step, R.next_config in Hstep;
    cbn [R.cfg_state R.cfg_control] in Hstep, Hrefs, Hnum, Hsafe, Hnumctrl.
  destruct ctrl as [|roots'|roots'|owner k|fr body k|fr direct pending k|fr direct k|fr k|k].
  all: cbn [control_safe B.bounded_control] in Hsafe, Hnumctrl; cbn [R.cfg_control] in Hstep.
  - destruct (R.queue_pop (R.queue st)) as [[owner rest]|] eqn:Hpop; [|discriminate].
    inversion Hstep; subst; destruct (references_pop Hrefs Hpop) as [Hnext Howner].
    split; [exact Hnext |exact (conj Howner I)].
  - destruct roots' as [|root remaining].
    + inversion Hstep; subst; exact (conj Hrefs I).
    + inversion Hsafe as [|? ? Hroot Hremaining]; subst.
      pose proof (B.references_observe root Hrefs) as Hobs.
      destruct (R.is_materialized (R.observe st root)); inversion Hstep; subst; split; [exact Hobs | |exact Hobs |].
      * exact Hremaining.
      * exact (conj Hroot Hremaining).
  - destruct (R.queue_pop (R.queue st)) as [[owner rest]|] eqn:Hpop.
    + inversion Hstep; subst; destruct (references_pop Hrefs Hpop) as [Hnext Howner].
      exact (conj Hnext (conj Howner Hsafe)).
    + inversion Hstep; subst; exact (conj Hrefs Hsafe).
  - destruct Hsafe as [Howner Hk]; inversion Hstep; subst; split.
    + apply B.references_materialize; assumption.
    + cbn [control_safe]; split; [apply B.frame_fresh; [apply B.references_materialize; assumption |exact Howner] |].
      split; [eapply initial_safe; eauto |exact Hk].
  - destruct Hsafe as [Hfr [Hcode Hk]]; destruct Hnumctrl as [Hfrnum [Hcnum Hknum]].
    destruct body as [direct|target next|target raw next|target next].
    + inversion Hstep; subst; split; [exact Hrefs |].
      cbn [control_safe]; split; [exact Hfr |split; [|exact Hk]].
      destruct Features.eliminate_dead_sides; [apply B.set_elements; exact (B.ref_previous Hfr) |constructor].
    + pose proof (safe_get_target Hcode) as Htarget.
      pose proof (B.references_observe target Hrefs) as Hobs.
      destruct (negb (R.is_materialized (R.observe st target) target) &&
        R.rank_lt (R.observe st target) (R.frame_owner fr) target)%bool.
      * inversion Hstep; subst; exact (conj Hobs (conj Htarget (conj Hfr (conj Hcode Hk)))).
      * set (st1 := if R.is_materialized (R.observe st target) target then R.observe st target else R.enqueue (R.observe st target) target) in *.
        assert (Hr1 : B.references (Sem.defined upper) st1).
        { unfold st1; destruct R.is_materialized; auto using B.references_enqueue. }
        assert (Hn1 : B.bounded_state (upper_value upper) st1).
        { unfold st1; destruct R.is_materialized; auto using B.bound_observe, B.bound_enqueue. }
        destruct (R.complete_get st1 fr target) as [[done next_fr] value] eqn:Hget.
        inversion Hstep; subst; destruct (B.references_get Hr1 Hfr Htarget Hget) as [Hdone Hnextfr].
        split; [exact Hdone |exact (conj Hnextfr (conj (@safe_after_get upper st1 fr target done next_fr value next Hn1 Hfrnum Hget Hcode) Hk))].
    + pose proof (safe_side_target Hcode) as Htarget.
      unfold R.record_side_input in Hstep.
      set (input := R.accumulated_side_input fr target raw) in *.
      set (fr1 := R.with_frame_side fr target input) in *.
      assert (Hfr1 : B.frame_refs (Sem.defined upper) fr1) by (apply B.frame_side; assumption).
      destruct (R.write_side_contribution (R.observe st target) fr1 target input) as [done changed] eqn:Hwrite.
      inversion Hstep; subst; apply safe_continue_side.
      * eapply B.references_write; [apply B.references_observe; exact Hrefs |exact Hfr1 |exact Htarget |exact Hwrite].
      * exact Hfr1.
      * exact Htarget.
      * eapply safe_side_continue; exact Hcode.
      * exact Hk.
    + pose proof (safe_spawn_target Hcode) as Htarget.
      pose proof (safe_spawn_continue Hcode) as Hnext.
      pose proof (B.references_observe target Hrefs) as Hobs.
      destruct (R.is_materialized (R.observe st target) target); [|destruct (R.rank_lt (R.observe st target) (R.frame_owner fr) target)].
      * inversion Hstep; subst; exact (conj Hobs (conj Hfr (conj Hnext Hk))).
      * inversion Hstep; subst; exact (conj Hobs (conj Htarget (conj Hfr (conj Hnext Hk)))).
      * inversion Hstep; subst; split; [|exact (conj Hfr (conj Hnext Hk))].
        apply B.references_materialize; [apply B.references_enqueue; assumption |exact Htarget].
  - destruct Hsafe as [Hfr [Hpending Hk]]; destruct pending as [|target remaining].
    + inversion Hstep; subst; split; [apply B.references_publish; assumption |exact (conj Hfr Hk)].
    + inversion Hpending as [|? ? Htarget Hremaining]; subst.
      destruct (S.mem target (R.frame_current_targets fr)).
      * inversion Hstep; subst; exact (conj Hrefs (conj Hfr (conj Hremaining Hk))).
      * destruct (R.write_side_contribution st fr target D.bottom) as [done changed] eqn:Hwrite.
        inversion Hstep; subst; apply safe_continue_dead; auto.
        eapply B.references_write; eauto.
  - destruct Hsafe as [Hfr Hk].
    destruct (R.set_value st fr direct) as [done next_fr] eqn:Hset.
    inversion Hstep; subst;
      destruct (@B.references_commit (Sem.defined upper) st fr direct done next_fr Hrefs Hfr Hset) as [Hdone Hnextfr].
    split; [apply B.references_requeue; [exact Hdone |exact (B.ref_owner Hfr)] |exact (conj Hnextfr Hk)].
  - destruct Hsafe as [Hfr Hk].
    destruct (R.queue_peek (R.queue st)) as [next|] eqn:Hpeek.
    + destruct (V.eq_dec next (R.frame_owner fr)) as [Hself|Hother].
      * destruct (R.queue_pop (R.queue st)) as [[head rest]|] eqn:Hpop; [|discriminate].
        inversion Hstep; subst; destruct (references_pop Hrefs Hpop) as [Hnext Hhead].
        split; [exact Hnext |]. cbn [control_safe]; split.
        -- apply B.frame_fresh; [exact Hnext |exact (B.ref_owner Hfr)].
        -- split; [eapply initial_safe; [exact Hmono |exact Hpost |exact (B.ref_owner Hfr)] |exact Hk].
      * destruct (R.rank_lt st (R.frame_owner fr) next).
        -- destruct (R.queue_pop (R.queue st)) as [[head rest]|] eqn:Hpop; [|discriminate].
           assert (head = next) by (pose proof (@B.peek_popped _ head rest Hpop); congruence); subst head.
           inversion Hstep; subst; destruct (references_pop Hrefs Hpop) as [Hnext Hhead].
           exact (conj Hnext (conj Hhead (conj Hfr Hk))).
        -- inversion Hstep; subst; split; [apply B.references_close; [exact Hrefs |exact (B.ref_owner Hfr)] |exact Hk].
    + inversion Hstep; subst; split; [apply B.references_close; [exact Hrefs |exact (B.ref_owner Hfr)] |exact Hk].
  - destruct k as [|roots'|fr target next k|fr next k|fr next k|fr direct pending k|fr k]; cbn [stack_safe] in Hsafe.
    + inversion Hstep; subst; exact (conj Hrefs I).
    + inversion Hstep; subst; exact (conj Hrefs Hsafe).
    + destruct Hsafe as [Hfr [Hcode Hk]].
      cbn [B.bounded_stack] in Hnumctrl; destruct Hnumctrl as [Hfrnum [Hnextnum Hknum]].
      pose proof (safe_get_target Hcode) as Htarget.
      destruct (R.complete_get st fr target) as [[done next_fr] value] eqn:Hget.
      inversion Hstep; subst; destruct (B.references_get Hrefs Hfr Htarget Hget) as [Hdone Hnextfr].
      split; [exact Hdone |exact (conj Hnextfr (conj (@safe_after_get upper st fr target done next_fr value next Hnum Hfrnum Hget Hcode) Hk))].
    + inversion Hstep; subst; exact (conj Hrefs Hsafe).
    + inversion Hstep; subst; exact (conj Hrefs Hsafe).
    + inversion Hstep; subst; exact (conj Hrefs Hsafe).
    + inversion Hstep; subst; exact (conj Hrefs Hsafe).
Qed.


Record comparison_invariant upper c : Prop := {
  comparison_numeric : B.bounded_config (upper_value upper) c;
  comparison_references : B.references (Sem.defined upper) (R.cfg_state c);
  comparison_code : control_safe upper (R.cfg_control c)
}.
Theorem reachable_comparison tf roots upper c : B.PartialSpec.monotonic_system tf ->
  Sem.post_solution tf roots upper -> B.steps tf (R.initial_config roots) c -> comparison_invariant upper c.
Proof.
  intros Hmono Hpost Hpath.
  assert (Hinitial : comparison_invariant upper (R.initial_config roots)).
  { constructor; [split; [apply B.bound_empty |exact I] |apply B.references_empty |].
    apply Forall_forall; intros owner Hin; exact (proj1 Hpost owner Hin). }
  revert Hinitial; induction Hpath as [initial |first next last Hstep Htail IH]; intros Hbefore; [exact Hbefore |].
  apply IH.
  constructor.
  - eapply numeric_step; [eapply control_code_ready; [exact Hmono |exact Hpost |exact (comparison_code Hbefore)]
    |exact (comparison_numeric Hbefore) |exact Hstep].
  - exact (proj1 (@references_code_step tf roots upper first next Hmono Hpost
      (comparison_numeric Hbefore) (comparison_references Hbefore) (comparison_code Hbefore) Hstep)).
  - exact (proj2 (@references_code_step tf roots upper first next Hmono Hpost
      (comparison_numeric Hbefore) (comparison_references Hbefore) (comparison_code Hbefore) Hstep)).
Qed.
Theorem successful_run_below fuel tf roots final upper : B.PartialSpec.monotonic_system tf ->
  Sem.post_solution tf roots upper -> R.solve_fuel fuel tf roots = Some final ->
  Sem.solution_le (B.PartialSpec.state_valuation final) upper.
Proof.
  intros Hmono Hpost Hrun; destruct (@B.successful_path fuel tf roots final Hrun) as [Hpath Hquiet].
  pose proof (@reachable_comparison tf roots upper (B.terminal final) Hmono Hpost Hpath) as Hinv.
  intros owner value Hlookup; change (M.lookup (R.sigma final) owner = Some value) in Hlookup.
  destruct (proj1 (B.refs_sigma (comparison_references Hinv) Hlookup)) as [candidate Hcandidate].
  exists candidate; split; [exact Hcandidate |].
  pose proof (B.bounded_sigma (proj1 (comparison_numeric Hinv)) owner) as Hvalue.
  cbn [B.terminal R.cfg_state] in Hvalue; rewrite (upper_lookup Hcandidate) in Hvalue.
  unfold R.sigma_value in Hvalue; rewrite Hlookup in Hvalue; exact Hvalue.
Qed.
Theorem successful_run_least fuel tf roots final : B.PartialSpec.monotonic_system tf ->
  R.solve_fuel fuel tf roots = Some final -> B.PartialSpec.least_final_state tf roots final.
Proof.
  intros Hmono Hrun; split; [exact (@B.successful_run_partial_correct fuel tf roots final Hrun) |].
  intros upper Hpost; eapply successful_run_below; eauto.
Qed.
Theorem successful_values_least fuel tf roots values : B.PartialSpec.monotonic_system tf ->
  R.solve_values_fuel fuel tf roots = Some values -> Sem.least_solution tf roots (fun x => M.lookup values x).
Proof.
  intros Hmono Hrun; unfold R.solve_values_fuel in Hrun.
  destruct (R.solve_fuel fuel tf roots) as [final |] eqn:Hfinal; [|discriminate].
  inversion Hrun; subst values; exact (@successful_run_least fuel tf roots final Hmono Hfinal).
Qed.
Theorem total_least_solution tf roots : Sem.finite_support tf roots -> B.PartialSpec.monotonic_system tf ->
  exists fuel final, R.solve_fuel fuel tf roots = Some final /\ B.PartialSpec.least_final_state tf roots final.
Proof.
  intros Hsupport Hmono; destruct (Sem.finite_support_constructor_witness Hsupport) as [finite _].
  destruct (@B.sufficient_fuel tf roots finite) as [fuel [final Hrun]].
  exists fuel, final; split; [exact Hrun |exact (@successful_run_least fuel tf roots final Hmono Hrun)].
Qed.
End Make.
