From TcSolvers Require Import common.proofs.PublicView.
From Stdlib Require Import List.
From TcSolvers Require Export common.Specification common.BoxUpdate common.JoinUpdate
  solvers.slr.common.DiscoveryOrderLaws
  solvers.slr.restarting.proofs.Proofs solvers.slr.restarting.proofs.PartialLeastness.
Set Implicit Arguments.

(** Public correctness, leastness, and ordinary-system precision results.
    The OneBox instance discharges the optional discovery and phase laws. *)
Module Make (V : VAR) (D : DOMAIN) (U : UPDATE V D)
  (S : SET V) (M : MAP V) (Rk : DISCOVERY_ORDER V)
  (Features : Restarting.FEATURES)
  (RankLaws : STABLE_DISCOVERY_ORDER_LAWS V Rk)
  (RankFinite : FINITE_DISCOVERY_ORDER_LAWS V Rk RankLaws)
  (DL : DOMAIN_LAWS D) (UL : UPDATE_LAWS V D U)
  (SL : SET_LAWS V S) (ML : MAP_LAWS V M).
  Module Internal := Proofs.Make V D U S M Rk Features RankLaws RankFinite DL UL SL ML.
  Module Sem := PublicView.Make V D Internal.R.ConstraintSystem Internal.Sem.
  Module R := Internal.R.
  Module PartialSpec := Internal.PartialSpec.
  Module Spec := Internal.PartialSpec.
  Include Spec.
  Definition terminates_to tf roots final := Internal.steps tf (R.initial_config roots) (Internal.terminal final) /\ Internal.quiescent final.
  Theorem semantic_termination : forall tf roots,
    Sem.finite_support tf roots -> exists final, terminates_to tf roots final.
  Proof.
    intros tf roots Hsupport;
    destruct (Internal.Sem.finite_support_constructor_witness Hsupport) as [finite _].
    exact (Internal.semantic_termination finite).
  Qed.
  Theorem sufficient_fuel : forall tf roots, Sem.finite_support tf roots ->
    exists fuel final, R.solve_fuel fuel tf roots = Some final.
  Proof.
    intros tf roots Hsupport.
    destruct (Internal.Sem.finite_support_constructor_witness Hsupport) as [finite _].
    exact (@Internal.sufficient_fuel tf roots finite).
  Qed.
  Definition fuel_stable := @Internal.solve_fuel_stable.
  Definition values_fuel_stable := @Internal.solve_values_fuel_stable.

  Theorem successful_run_correct : forall fuel tf roots final,
    R.solve_fuel fuel tf roots = Some final -> correct_final_state tf roots final.
  Proof. exact Internal.successful_run_partial_correct. Qed.
  Theorem successful_values_correct : forall fuel tf roots values,
    R.solve_values_fuel fuel tf roots = Some values ->
    Sem.post_solution tf roots (fun x => M.lookup values x).
  Proof.
    intros fuel tf roots values Hrun; unfold R.solve_values_fuel in Hrun.
    destruct (R.solve_fuel fuel tf roots) as [final |] eqn:Hfinal; [|discriminate].
    inversion Hrun; subst values; exact (@successful_run_correct fuel tf roots final Hfinal).
  Qed.

  Corollary total_correct : forall tf roots, Sem.finite_support tf roots ->
    exists fuel final, R.solve_fuel fuel tf roots = Some final /\ correct_final_state tf roots final.
  Proof.
    intros tf roots Hsupport.
    destruct (sufficient_fuel Hsupport) as [fuel [final Hrun]].
    exists fuel, final; split; [exact Hrun |].
    exact (@successful_run_correct fuel tf roots final Hrun).
  Qed.
End Make.



(** Strong leastness compares arbitrary partial valuation domains. *)
Module LeastSolutionMake := PartialLeastness.Make.

Module OrdinaryFixedPointMake (V : VAR) (D : DOMAIN) (WN : WIDEN_NARROW D).
  Module U := OneBoxUpdate V D WN.
  Module WithLaws (DL : DOMAIN_LAWS D) (WNL : WIDEN_NARROW_LAWS D WN)
    (UL : UPDATE_LAWS V D U).
    Module WithCollections (S : SET V) (M : MAP V) (Features : Restarting.FEATURES)
      (SL : SET_LAWS V S) (ML : MAP_LAWS V M).
      Module Ranks := ListDiscoveryOrder V.
      Module RL := ListDiscoveryOrderLaws V.
      Module RF := ListFiniteDiscoveryOrderLaws V.
      Module Internal := Proofs.Make V D U S M Ranks Features RL RF DL UL SL ML.
      Module Sem.
        Include Internal.Sem.
        Module R := Internal.R.
        Module ConstraintSyntax := Internal.Syntax.
        Definition step := Internal.step.
        Definition steps := Internal.steps.
        Definition StepsRefl := Internal.steps_refl.
        Definition StepsStep := Internal.steps_cons.
        Definition quiescent (st : R.state) := R.queue_peek (R.queue st) = None.
        Definition terminal_config := Internal.terminal.
        Definition terminates_to tf roots final :=
          steps tf (R.initial_config roots) (terminal_config final) /\ quiescent final.
        Definition rhs_observes_spawns_supported := Internal.supported_spawns.
        Definition observes_at_deterministic := Internal.observation_unique.
      End Sem.
      Module R := Internal.R.
          Module Spec := Internal.PartialSpec.
      Include Spec.
      Definition discovery : Internal.first_discovery_laws.
      Proof.
        constructor.
        - intros order target next rank variable Hobserve [variable_rank Hlookup].
          unfold Ranks.observe in Hobserve; destruct (Ranks.lookup order target) eqn:Htarget; inversion Hobserve; subst next rank.
          + right; exists variable_rank; exact Hlookup.
          + cbn in Hlookup; destruct (V.eq_dec variable target) as [Heq|Hneq].
            * left; exact Heq.
            * right; exists variable_rank; exact Hlookup.
        - intros order target next rank owner old_rank Hvalid Hfresh Howner Hobserve.
          destruct (@RL.observe_fresh order target next rank Hfresh Hobserve) as [-> _].
          exact (@RL.lookup_bound order owner old_rank Hvalid Howner).
      Qed.
      Definition phases : Internal.ordinary_phase_laws.
      Proof.
        refine {| Internal.phase_safe := U.avoids_fallback;
          Internal.phase_narrowing := fun phase => phase = U.BoxN |}.
        - apply U.initial_avoids_fallback.
        - intros owner Hnarrow; discriminate.
        - intros owner phase old input Hsafe Hinput;
            exact (@U.admissible_update_avoids_fallback false owner phase old input Hsafe Hinput).
        - intros owner phase old input Hsafe Hnarrow; destruct phase;
            cbn [U.update] in Hnarrow; destruct (D.leq input old) eqn:Hle; try discriminate; reflexivity.
        - intros owner phase old input Hsafe Hinput; destruct phase; [| |exfalso; apply Hsafe; reflexivity];
            cbn [U.update]; rewrite Hinput; apply WNL.narrow_upper; exact Hinput.
      Defined.
      Lemma update_narrow owner phase old input : Internal.phase_safe phases phase ->
        D.leq input old = true -> snd (U.update false owner phase old input) = WN.narrow old input.
      Proof.
        intros Hsafe Hinput; destruct phase; [| |exfalso; apply Hsafe; reflexivity];
          cbn [U.update]; rewrite Hinput; reflexivity.
      Qed.
      Definition narrowing_fixed := narrowing_fixed_with WN.narrow (fun _ _ direct => direct).
      Definition control_avoids_fallback := Internal.control_avoids_fallback phases.
      Definition avoids_fallback (tf : R.ConstraintSystem.system) (roots : list V.t) :=
        forall c, Sem.steps tf (R.initial_config roots) c -> control_avoids_fallback (R.cfg_control c).
      (** Fallback avoidance and narrowing fixedness for finite ordinary systems. *)
      Theorem ordinary_avoids_fallback : forall tf roots,
        Sem.finite_system tf roots -> monotonic_system tf -> no_side_effects tf -> avoids_fallback tf roots.
      Proof. intros tf roots _; exact (@Internal.ordinary_avoids_fallback discovery phases tf roots). Qed.
      Theorem successful_run_fixed : Features.recompute_controlled = true ->
        forall fuel tf roots final, Sem.finite_system tf roots -> monotonic_system tf -> no_side_effects tf ->
        R.solve_fuel fuel tf roots = Some final -> narrowing_fixed tf final.
      Proof.
        intros Hon fuel tf roots final _; exact (@Internal.successful_run_fixed discovery phases WN.narrow
          WNL.narrow_lower WNL.narrow_upper update_narrow fuel tf roots final Hon).
      Qed.
      (** Fallback avoidance and successful-run fixedness also hold without
          a finite-system premise. *)
      Definition ordinary_avoids_fallback_unbounded := @Internal.ordinary_avoids_fallback discovery phases.
      Definition successful_run_fixed_unbounded := @Internal.successful_run_fixed discovery phases WN.narrow
        WNL.narrow_lower WNL.narrow_upper update_narrow.
      Theorem total_fixed tf roots : Features.recompute_controlled = true ->
        Sem.finite_support tf roots -> monotonic_system tf -> no_side_effects tf ->
        exists fuel final, R.solve_fuel fuel tf roots = Some final /\
          correct_final_state tf roots final /\ narrowing_fixed tf final.
      Proof.
        intros Hon Hsupport Hmono Hpure.
        destruct (Internal.Sem.finite_support_constructor_witness Hsupport) as [finite _].
        destruct (@Internal.sufficient_fuel tf roots finite) as [fuel [final Hrun]].
        exists fuel, final; split; [exact Hrun |split].
        - exact (@Internal.successful_run_partial_correct fuel tf roots final Hrun).
        - exact (@Internal.successful_run_fixed discovery phases WN.narrow
            WNL.narrow_lower WNL.narrow_upper update_narrow fuel tf roots final Hon Hmono Hpure Hrun).
      Qed.
    End WithCollections.
  End WithLaws.
End OrdinaryFixedPointMake.

(** Concrete public instances, retained for existing clients. *)

