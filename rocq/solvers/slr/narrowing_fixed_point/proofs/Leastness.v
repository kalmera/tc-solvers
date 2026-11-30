From TcSolvers Require Import solvers.slr.narrowing_fixed_point.NarrowingFixedPoint.
From Stdlib Require Import List Bool.
From TcSolvers Require Import common.Specification common.JoinUpdate
  solvers.slr.common.DiscoveryOrderLaws
  solvers.slr.narrowing_fixed_point.proofs.Proofs.
Import ListNotations.
Set Implicit Arguments.

(** Strong comparison for the batched machine. Publication and retries preserve
    the candidate-domain invariant of the shared core comparison. *)
Module Make (V : VAR) (D : DOMAIN) (U : UPDATE V D)
  (S : SET V) (M : MAP V) (Features : Core.FEATURES)
  (DL : DOMAIN_LAWS D) (UL : UPDATE_LAWS V D U)
  (UBL : UPPER_BOUND_UPDATE_LAWS V D U)
  (SL : SET_LAWS V S) (ML : MAP_LAWS V M).
Module P := Proofs.Make V D U S M Features DL UL SL ML.
Module Core := P.B.PartialOrder UBL.
Module R := P.R.
Module N := P.N.
Module Sem := P.Sem.
Module Spec := P.B.PartialSpec.
Include Spec.

Lemma references_clear Q st owner : P.B.references Q st -> P.B.references Q (N.clear_owner st owner).
Proof.
  intro Hrefs; apply P.B.references_queue; [exact Hrefs |].
  apply Forall_forall; intros target Hin; apply filter_In in Hin.
  eapply Forall_forall; [exact (P.B.refs_queue Hrefs) |exact (proj1 Hin)].
Qed.
Lemma references_demand Q st target : P.B.references Q st -> Q target -> P.B.references Q (N.demand_target st target).
Proof.
  intros Hrefs Htarget; unfold N.demand_target; destruct R.is_materialized; [exact Hrefs |].
  apply P.B.references_materialize; [apply P.B.references_enqueue; assumption |exact Htarget].
Qed.
Lemma references_requeue Q before after source target : P.B.references Q after -> Q source ->
  P.B.references Q (N.requeue_source before after source target).
Proof. intros Hrefs Hsource; unfold N.requeue_source; destruct N.cell_changed; auto using P.B.references_enqueue. Qed.
Lemma references_finish Q before after fr target changed : P.B.references Q after -> Q (R.frame_owner fr) -> Q target ->
  P.B.references Q (N.finish_write before after fr target changed).
Proof.
  intros Hrefs Hsource Htarget; unfold N.finish_write; apply references_demand; [|exact Htarget].
  destruct changed; [apply P.B.references_enqueue; [|exact Htarget] |]; apply references_requeue; assumption.
Qed.
Lemma references_publication Q targets st fr : P.B.references Q st -> P.B.frame_refs Q fr -> Forall Q targets ->
  P.B.references Q (N.publish targets st fr).
Proof.
  intros Hrefs Hfr Htargets; revert st Hrefs; induction Htargets; intros st Hrefs;
    cbn -[R.write_side_contribution N.finish_write]; [exact Hrefs |].
  destruct (R.write_side_contribution st fr x _) as [next changed] eqn:Hw.
  apply IHHtargets, references_finish; [|exact (P.B.ref_owner Hfr) |exact H].
  eapply P.B.references_write; eauto.
Qed.
Lemma suspend_safe tf roots upper st fr k target rest : P.B.PartialSpec.monotonic_system tf ->
  Sem.post_solution tf roots upper -> P.B.references (Sem.defined upper) st ->
  P.B.frame_refs (Sem.defined upper) fr -> Core.stack_safe upper k ->
  N.pending_above st (R.frame_owner fr) = Some (target,rest) ->
  P.B.references (Sem.defined upper) (R.cfg_state (N.suspend_commit tf st fr k target rest)) /\
  Core.control_safe upper (R.cfg_control (N.suspend_commit tf st fr k target rest)).
Proof.
  intros Hmono Hpost Hrefs Hfr Hk Hp.
  destruct (Core.references_pop Hrefs (proj1 (proj2 (P.pending_spec Hp)))) as [Hnext Htarget].
  unfold N.suspend_commit; split; [exact Hnext |].
  cbn [Core.control_safe Core.stack_safe R.cfg_control]. split; [exact Htarget |].
  split; [apply P.B.frame_fresh; [exact Hrefs |exact (P.B.ref_owner Hfr)] |].
  split; [eapply Core.initial_safe; [exact Hmono |exact Hpost |exact (P.B.ref_owner Hfr)] |exact Hk].
Qed.

Theorem references_code_step tf roots upper before after : P.B.PartialSpec.monotonic_system tf ->
  Sem.post_solution tf roots upper -> P.B.bounded_config (Core.upper_value upper) before ->
  P.B.references (Sem.defined upper) (R.cfg_state before) -> Core.control_safe upper (R.cfg_control before) ->
  P.step tf before after -> P.B.references (Sem.defined upper) (R.cfg_state after) /\
  Core.control_safe upper (R.cfg_control after).
Proof.
  intros Hmono Hpost Hnum Hrefs Hsafe Hstep; apply P.step_view in Hstep; destruct Hstep.
  - eapply Core.references_code_step; eauto.
  - destruct Hsafe as [Howner Hk]; split.
    + apply P.B.references_materialize; [apply references_clear; exact Hrefs |exact Howner].
    + cbn [Core.control_safe]; split.
      * apply P.B.frame_fresh; [apply P.B.references_materialize; [apply references_clear; exact Hrefs |exact Howner] |exact Howner].
      * split; [eapply Core.initial_safe; eauto |exact Hk].
  - destruct Hsafe as [Hfr [Hcode Hk]].
    pose proof (Core.safe_side_target Hcode) as Htarget; split; [apply P.B.references_observe; exact Hrefs |].
    cbn [Core.control_safe]; split; [apply P.B.frame_side; assumption |].
    split; [eapply Core.safe_side_continue; exact Hcode |exact Hk].
  - destruct Hsafe as [Hfr [Hpending Hk]]; split.
    + apply P.B.references_publish; [|exact Hfr].
      apply references_publication; [exact Hrefs |exact Hfr |apply P.B.set_elements; exact (P.B.ref_current Hfr)].
    + exact (conj Hfr Hk).
  - destruct Hsafe as [Hfr [Hpending Hk]]; inversion Hpending as [|? ? Htarget Hrest]; subst.
    apply Core.safe_continue_dead; [|exact Hfr |exact Htarget |exact Hrest |exact Hk].
    apply references_demand; [|exact Htarget].
    apply references_requeue; [|exact (P.B.ref_owner Hfr)].
    eapply P.B.references_write; eauto.
  - destruct Hsafe as [Hfr Hk]; eapply suspend_safe; eauto.
  - destruct Hsafe as [Hfr Hk]; split; [apply references_clear; exact Hrefs |].
    cbn [Core.control_safe]; split.
    + apply P.B.frame_fresh; [apply references_clear; exact Hrefs |exact (P.B.ref_owner Hfr)].
    + split; [eapply Core.initial_safe; [exact Hmono |exact Hpost |exact (P.B.ref_owner Hfr)] |exact Hk].
  - destruct Hsafe as [Hfr [Hcode Hk]]; eapply suspend_safe; eauto.
  - split; [apply references_clear; exact Hrefs |exact Hsafe].
Qed.
Theorem numeric_step tf roots upper before after : Spec.monotonic_system tf ->
  Sem.post_solution tf roots upper -> Core.control_safe upper (R.cfg_control before) ->
  P.B.bounded_config (Core.upper_value upper) before -> P.step tf before after ->
  P.B.bounded_config (Core.upper_value upper) after.
Proof.
  intros Hmono Hpost Hsafe [Hst Hctrl] Hstep; apply P.step_view in Hstep; destruct Hstep.
  - eapply Core.numeric_step; [eapply Core.control_code_ready; eauto |split; eauto |exact H].
  - eapply (@Core.numeric_step tf (Core.upper_value upper)
      (P.B.configuration (N.clear_owner st owner) (R.StartEpisode owner k)));
      [eapply Core.control_code_ready; eauto | |reflexivity].
    split; [apply P.B.bound_queue; exact Hst |exact Hctrl].
  - destruct Hctrl as [Hfr [Hbody Hk]].
    inversion Hbody; subst; split; [apply P.B.bound_observe; exact Hst |].
    cbn [P.B.bounded_control P.B.configuration R.cfg_control]; split.
    + apply P.B.bound_frame_side; [exact Hfr |apply P.B.bound_accumulated; auto].
    + auto.
  - destruct Hctrl as [Hfr [Hdirect Hk]]; split.
    + apply P.B.bound_publish, P.publication_bounded; [exact UBL.update_preserves_upper_bound |exact Hst |exact Hfr].
    + exact (conj Hfr (conj Hdirect Hk)).
  - destruct Hctrl as [Hfr [Hdirect Hk]].
    eapply P.B.bound_continue_dead; [apply P.demand_bounded, P.requeue_bounded |exact Hfr |exact Hdirect |exact Hk].
    eapply P.B.bound_write; [exact UBL.update_preserves_upper_bound |exact Hst |apply DL.bottom_least |exact H].
  - destruct Hctrl as [Hfr [Hdirect Hk]]; destruct Hsafe as [Href Hstack].
    unfold P.B.bounded_config, N.suspend_commit; cbn [R.cfg_control R.cfg_state P.B.bounded_control P.B.bounded_stack]; split.
    + apply P.B.bound_queue; exact Hst.
    + split; [apply P.B.bound_frame_fresh |split; [|exact Hk]].
      apply Core.safe_numeric; eapply Core.initial_safe; [exact Hmono |exact Hpost |exact (P.B.ref_owner Href)].
  - destruct Hctrl as [Hfr [Hdirect Hk]]; destruct Hsafe as [Href Hstack].
    unfold P.B.bounded_config, N.retry_current; cbn [R.cfg_control R.cfg_state P.B.bounded_control]; split.
    + apply P.B.bound_queue; exact Hst.
    + split; [apply P.B.bound_frame_fresh |split; [|exact Hk]].
      apply Core.safe_numeric; eapply Core.initial_safe; [exact Hmono |exact Hpost |exact (P.B.ref_owner Href)].
  - destruct Hctrl as [Hfr [Hbody Hk]]; destruct Hsafe as [Href [Hcode Hstack]].
    unfold P.B.bounded_config, N.suspend_commit; cbn [R.cfg_control R.cfg_state P.B.bounded_control P.B.bounded_stack]; split.
    + apply P.B.bound_queue; exact Hst.
    + split; [apply P.B.bound_frame_fresh |split; [|exact Hk]].
      apply Core.safe_numeric; eapply Core.initial_safe; [exact Hmono |exact Hpost |exact (P.B.ref_owner Href)].
  - split; [apply P.B.bound_queue; exact Hst |exact Hctrl].
Qed.

Record comparison_invariant upper c : Prop := {
  comparison_numeric : P.B.bounded_config (Core.upper_value upper) c;
  comparison_references : P.B.references (Sem.defined upper) (R.cfg_state c);
  comparison_code : Core.control_safe upper (R.cfg_control c)
}.
Theorem reachable_comparison tf roots upper c : Spec.monotonic_system tf ->
  Sem.post_solution tf roots upper -> P.steps tf (R.initial_config roots) c -> comparison_invariant upper c.
Proof.
  intros Hmono Hpost Hpath.
  assert (Hinitial : comparison_invariant upper (R.initial_config roots)).
  { constructor; [split; [apply P.B.bound_empty |exact I] |apply P.B.references_empty |].
    apply Forall_forall; intros owner Hin; exact (proj1 Hpost owner Hin). }
  revert Hinitial; induction Hpath as [initial |first next last Hstep Htail IH]; intros Hbefore; [exact Hbefore |].
  apply IH; constructor.
  - eapply numeric_step; [exact Hmono |exact Hpost |exact (comparison_code Hbefore)
      |exact (comparison_numeric Hbefore) |exact Hstep].
  - exact (proj1 (@references_code_step tf roots upper first next Hmono Hpost
      (comparison_numeric Hbefore) (comparison_references Hbefore) (comparison_code Hbefore) Hstep)).
  - exact (proj2 (@references_code_step tf roots upper first next Hmono Hpost
      (comparison_numeric Hbefore) (comparison_references Hbefore) (comparison_code Hbefore) Hstep)).
Qed.
Theorem successful_run_below fuel tf roots final upper : Spec.monotonic_system tf ->
  Sem.post_solution tf roots upper -> N.solve_fuel fuel tf roots = Some final ->
  Sem.solution_le (Spec.state_valuation final) upper.
Proof.
  intros Hmono Hpost Hrun; destruct (@P.successful_path fuel tf roots final Hrun) as [Hpath Hquiet].
  pose proof (@reachable_comparison tf roots upper (P.B.terminal final) Hmono Hpost Hpath) as Hinv.
  intros owner value Hlookup; change (M.lookup (R.sigma final) owner = Some value) in Hlookup.
  destruct (proj1 (P.B.refs_sigma (comparison_references Hinv) Hlookup)) as [candidate Hcandidate].
  exists candidate; split; [exact Hcandidate |].
  pose proof (P.B.bounded_sigma (proj1 (comparison_numeric Hinv)) owner) as Hvalue.
  cbn [P.B.terminal R.cfg_state] in Hvalue; rewrite (Core.upper_lookup Hcandidate) in Hvalue.
  unfold R.sigma_value in Hvalue; rewrite Hlookup in Hvalue; exact Hvalue.
Qed.
Theorem successful_run_least fuel tf roots final : Spec.monotonic_system tf ->
  N.solve_fuel fuel tf roots = Some final -> Spec.least_final_state tf roots final.
Proof.
  intros Hmono Hrun; split; [exact (@P.successful_run_partial_correct fuel tf roots final Hrun) |].
  intros upper Hpost; eapply successful_run_below; eauto.
Qed.
Theorem successful_values_least fuel tf roots values : Spec.monotonic_system tf ->
  N.solve_values_fuel fuel tf roots = Some values -> Sem.least_solution tf roots (fun x => M.lookup values x).
Proof.
  intros Hmono Hrun; unfold N.solve_values_fuel in Hrun.
  destruct (N.solve_fuel fuel tf roots) as [final |] eqn:Hfinal; [|discriminate].
  inversion Hrun; subst values; exact (@successful_run_least fuel tf roots final Hmono Hfinal).
Qed.
Theorem total_least_solution tf roots : Sem.finite_support tf roots -> Spec.monotonic_system tf ->
  exists fuel final, N.solve_fuel fuel tf roots = Some final /\ Spec.least_final_state tf roots final.
Proof.
  intros Hsupport Hmono; destruct (Sem.finite_support_constructor_witness Hsupport) as [finite _].
  destruct (@P.sufficient_fuel tf roots finite) as [fuel [final Hrun]].
  exists fuel, final; split; [exact Hrun |exact (@successful_run_least fuel tf roots final Hmono Hrun)].
Qed.
End Make.
