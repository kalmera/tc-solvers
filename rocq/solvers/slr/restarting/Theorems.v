From TcSolvers Require Export common.Specification solvers.slr.common.DiscoveryOrderLaws
  solvers.slr.restarting.Restarting.
From TcSolvers Require Import common.proofs.PublicView
  solvers.slr.restarting.proofs.Proofs solvers.slr.restarting.proofs.PartialLeastness solvers.slr.restarting.proofs.Precision.
Set Implicit Arguments.

Module Make (V : VAR) (D : DOMAIN) (U : UPDATE V D)
  (S : SET V) (M : MAP V) (Rk : DISCOVERY_ORDER V)
  (Features : Restarting.FEATURES)
  (RankLaws : STABLE_DISCOVERY_ORDER_LAWS V Rk)
  (RankFinite : FINITE_DISCOVERY_ORDER_LAWS V Rk RankLaws)
  (DL : DOMAIN_LAWS D) (UL : UPDATE_LAWS V D U)
  (SL : SET_LAWS V S) (ML : MAP_LAWS V M).
  Module Internal := Proofs.Make V D U S M Rk Features RankLaws RankFinite DL UL SL ML.
  Module R := Internal.R.
  Module Sem := PublicView.Make V D R.ConstraintSystem Internal.Sem.
  Module Spec := Specification.FinalState V D M R.ConstraintSystem Sem Internal.Store.
  Include Spec.

  Theorem semantic_termination tf roots : Sem.finite_support tf roots ->
    exists final, Specification.terminates_to (R.next_config tf) R.terminal_state
      (R.initial_config roots) final.
  Proof. exact (@Internal.public_semantic_termination tf roots). Qed.
  Theorem sufficient_fuel tf roots : Sem.finite_support tf roots ->
    exists fuel final, R.solve_fuel fuel tf roots = Some final.
  Proof.
    intro Hsupport; destruct (Internal.Sem.finite_support_constructor_witness Hsupport) as [finite _].
    exact (@Internal.sufficient_fuel tf roots finite).
  Qed.
  Theorem fuel_stable fuel extra tf roots final :
    R.solve_fuel fuel tf roots = Some final ->
    R.solve_fuel (fuel + extra) tf roots = Some final.
  Proof. exact (@Internal.solve_fuel_stable fuel extra tf roots final). Qed.
  Theorem values_fuel_stable fuel extra tf roots values :
    R.solve_values_fuel fuel tf roots = Some values ->
    R.solve_values_fuel (fuel + extra) tf roots = Some values.
  Proof. exact (@Internal.solve_values_fuel_stable fuel extra tf roots values). Qed.
  Theorem successful_run_correct fuel tf roots final :
    R.solve_fuel fuel tf roots = Some final -> correct_final_state tf roots final.
  Proof. exact (@Internal.successful_run_partial_correct fuel tf roots final). Qed.
  Theorem successful_values_correct fuel tf roots values :
    R.solve_values_fuel fuel tf roots = Some values ->
    Sem.post_solution tf roots (fun x => M.lookup values x).
  Proof.
    unfold R.solve_values_fuel; destruct (R.solve_fuel fuel tf roots) as [final|] eqn:Hrun;
      [|discriminate]; intro H; inversion H; subst values.
    exact (@successful_run_correct fuel tf roots final Hrun).
  Qed.
  Theorem total_correct tf roots : Sem.finite_support tf roots ->
    exists fuel final, R.solve_fuel fuel tf roots = Some final /\ correct_final_state tf roots final.
  Proof.
    intro Hsupport; destruct (sufficient_fuel Hsupport) as [fuel [final Hrun]].
    exists fuel, final; split; [exact Hrun |exact (@successful_run_correct fuel tf roots final Hrun)].
  Qed.
End Make.

Module LeastSolutionMake (V : VAR) (D : DOMAIN) (U : UPDATE V D)
  (S : SET V) (M : MAP V) (Ranks : DISCOVERY_ORDER V)
  (Features : Restarting.FEATURES)
  (RL : STABLE_DISCOVERY_ORDER_LAWS V Ranks)
  (RF : FINITE_DISCOVERY_ORDER_LAWS V Ranks RL)
  (DL : DOMAIN_LAWS D) (UL : UPDATE_LAWS V D U)
  (UBL : UPPER_BOUND_UPDATE_LAWS V D U)
  (SL : SET_LAWS V S) (ML : MAP_LAWS V M).
  Module Internal := PartialLeastness.Make V D U S M Ranks Features RL RF DL UL UBL SL ML.
  Module R := Internal.R.
  Module Sem := PublicView.Make V D R.ConstraintSystem Internal.Sem.
  Module Spec := Specification.FinalState V D M R.ConstraintSystem Sem Internal.B.Store.
  Include Spec.

  Theorem successful_run_below fuel tf roots final upper : Sem.monotonic_system tf ->
    Sem.post_solution tf roots upper -> R.solve_fuel fuel tf roots = Some final ->
    Sem.solution_le (state_valuation final) upper.
  Proof. exact (@Internal.successful_run_below fuel tf roots final upper). Qed.
  Theorem successful_run_least fuel tf roots final : Sem.monotonic_system tf ->
    R.solve_fuel fuel tf roots = Some final -> least_final_state tf roots final.
  Proof. exact (@Internal.successful_run_least fuel tf roots final). Qed.
  Theorem successful_values_least fuel tf roots values : Sem.monotonic_system tf ->
    R.solve_values_fuel fuel tf roots = Some values ->
    Sem.least_solution tf roots (fun x => M.lookup values x).
  Proof. exact (@Internal.successful_values_least fuel tf roots values). Qed.
  Theorem total_least_solution tf roots : Sem.finite_support tf roots -> Sem.monotonic_system tf ->
    exists fuel final, R.solve_fuel fuel tf roots = Some final /\ least_final_state tf roots final.
  Proof. exact (@Internal.total_least_solution tf roots). Qed.
End LeastSolutionMake.

Module OrdinaryFixedPointMake (V : VAR) (D : DOMAIN) (WN : WIDEN_NARROW D).
  Module Policy := Precision.Make V D WN.
  Module U := Policy.U.
  Module WithLaws (DL : DOMAIN_LAWS D) (WNL : WIDEN_NARROW_LAWS D WN)
    (UL : UPDATE_LAWS V D U).
    Module Lawful := Policy.WithLaws DL WNL UL.
    Module WithCollections (S : SET V) (M : MAP V) (Features : Restarting.FEATURES)
      (SL : SET_LAWS V S) (ML : MAP_LAWS V M).
      Module Internal := Lawful.WithCollections S M Features SL ML.
      Module R := Internal.R.
      Module Sem := PublicView.Make V D R.ConstraintSystem Internal.Sem.
      Module Spec := Specification.FinalState V D M R.ConstraintSystem Sem Internal.Internal.Store.
      Include Spec.
      Definition narrowing_fixed := Spec.narrowing_fixed_with WN.narrow
        (fun _ _ direct => direct).
      Theorem successful_run_fixed : Features.recompute_controlled = true ->
        forall fuel tf roots final, Sem.monotonic_system tf ->
        Sem.no_side_effects tf ->
        R.solve_fuel fuel tf roots = Some final -> narrowing_fixed tf final.
      Proof.
        intros Hon fuel tf roots final Hmono Hpure Hrun.
        eapply Internal.Spec.fixed_to_model; [intros; reflexivity |].
        exact (@Internal.successful_run_fixed_unbounded fuel tf roots final Hon Hmono Hpure Hrun).
      Qed.
      Theorem ordinary_avoids_fallback tf roots :
        Sem.monotonic_system tf ->
        Sem.no_side_effects tf ->
        Specification.avoids_fallback (R.next_config tf) (R.initial_config roots)
          Internal.owner_phases U.Widen.
      Proof. exact (@Internal.public_avoids_fallback tf roots). Qed.
      Theorem total_fixed tf roots :
        Features.recompute_controlled = true -> Sem.finite_support tf roots ->
        Sem.monotonic_system tf ->
        Sem.no_side_effects tf ->
        exists fuel final, R.solve_fuel fuel tf roots = Some final /\
          correct_final_state tf roots final /\ narrowing_fixed tf final.
      Proof.
        intros Hon Hsupport Hmono Hpure.
        destruct (@Internal.total_fixed tf roots Hon Hsupport Hmono Hpure)
          as [fuel [final [Hrun [Hcorrect _]]]].
        exists fuel, final; split; [exact Hrun |split; [exact Hcorrect |]].
        eapply successful_run_fixed; eauto.
      Qed.
    End WithCollections.
  End WithLaws.
End OrdinaryFixedPointMake.

