From TcSolvers Require Export common.Specification solvers.slr.common.DiscoveryOrderLaws
  solvers.slr.narrowing_fixed_point.NarrowingFixedPoint.
From TcSolvers Require Import common.proofs.PublicView
  solvers.slr.narrowing_fixed_point.proofs.Proofs solvers.slr.narrowing_fixed_point.proofs.Leastness solvers.slr.narrowing_fixed_point.proofs.Precision.
Set Implicit Arguments.

Module Correctness (V : VAR) (D : DOMAIN) (U : UPDATE V D)
  (S : SET V) (M : MAP V) (Features : Core.FEATURES)
  (DL : DOMAIN_LAWS D) (UL : UPDATE_LAWS V D U)
  (SL : SET_LAWS V S) (ML : MAP_LAWS V M).
  Module Internal := Proofs.Make V D U S M Features DL UL SL ML.
  Module R := Internal.R.
  Module N := Internal.N.
  Module Sem := PublicView.Make V D R.ConstraintSystem Internal.Sem.
  Module Spec := Specification.FinalState V D M R.ConstraintSystem Sem Internal.B.Store.
  Include Spec.

  Theorem semantic_termination tf roots : Sem.finite_support tf roots ->
    exists final, Specification.terminates_to (N.next_config tf) R.terminal_state
      (R.initial_config roots) final.
  Proof. exact (@Internal.public_semantic_termination tf roots). Qed.
  Theorem sufficient_fuel tf roots : Sem.finite_support tf roots ->
    exists fuel final, N.solve_fuel fuel tf roots = Some final.
  Proof.
    intro Hsupport; destruct (Internal.Sem.finite_support_constructor_witness Hsupport) as [finite _].
    exact (@Internal.sufficient_fuel tf roots finite).
  Qed.
  Theorem fuel_stable fuel extra tf roots final :
    N.solve_fuel fuel tf roots = Some final ->
    N.solve_fuel (fuel + extra) tf roots = Some final.
  Proof. exact (@Internal.N.solve_fuel_stable fuel extra tf roots final). Qed.
  Theorem values_fuel_stable fuel extra tf roots values :
    N.solve_values_fuel fuel tf roots = Some values ->
    N.solve_values_fuel (fuel + extra) tf roots = Some values.
  Proof. exact (@Internal.N.solve_values_fuel_stable fuel extra tf roots values). Qed.
  Theorem successful_run_correct fuel tf roots final :
    N.solve_fuel fuel tf roots = Some final -> correct_final_state tf roots final.
  Proof. exact (@Internal.successful_run_partial_correct fuel tf roots final). Qed.
  Theorem successful_values_correct fuel tf roots values :
    N.solve_values_fuel fuel tf roots = Some values ->
    Sem.post_solution tf roots (fun x => M.lookup values x).
  Proof.
    unfold N.solve_values_fuel; destruct (N.solve_fuel fuel tf roots) as [final|] eqn:Hrun;
      [|discriminate]; intro H; inversion H; subst values.
    exact (@successful_run_correct fuel tf roots final Hrun).
  Qed.
  Theorem total_correct tf roots : Sem.finite_support tf roots ->
    exists fuel final, N.solve_fuel fuel tf roots = Some final /\ correct_final_state tf roots final.
  Proof.
    intro Hsupport; destruct (sufficient_fuel Hsupport) as [fuel [final Hrun]].
    exists fuel, final; split; [exact Hrun |exact (@successful_run_correct fuel tf roots final Hrun)].
  Qed.
End Correctness.

Module LeastSolutionMake (V : VAR) (D : DOMAIN) (U : UPDATE V D)
  (S : SET V) (M : MAP V) (Features : Core.FEATURES)
  (DL : DOMAIN_LAWS D) (UL : UPDATE_LAWS V D U)
  (UBL : UPPER_BOUND_UPDATE_LAWS V D U)
  (SL : SET_LAWS V S) (ML : MAP_LAWS V M).
  Module Internal := Leastness.Make V D U S M Features DL UL UBL SL ML.
  Module R := Internal.R.
  Module N := Internal.N.
  Module Sem := PublicView.Make V D R.ConstraintSystem Internal.Sem.
  Module Spec := Specification.FinalState V D M R.ConstraintSystem Sem Internal.P.B.Store.
  Include Spec.

  Theorem successful_run_below fuel tf roots final upper : Sem.monotonic_system tf ->
    Sem.post_solution tf roots upper -> N.solve_fuel fuel tf roots = Some final ->
    Sem.solution_le (state_valuation final) upper.
  Proof. exact (@Internal.successful_run_below fuel tf roots final upper). Qed.
  Theorem successful_run_least fuel tf roots final : Sem.monotonic_system tf ->
    N.solve_fuel fuel tf roots = Some final -> least_final_state tf roots final.
  Proof. exact (@Internal.successful_run_least fuel tf roots final). Qed.
  Theorem successful_values_least fuel tf roots values : Sem.monotonic_system tf ->
    N.solve_values_fuel fuel tf roots = Some values ->
    Sem.least_solution tf roots (fun x => M.lookup values x).
  Proof. exact (@Internal.successful_values_least fuel tf roots values). Qed.
  Theorem total_least_solution tf roots : Sem.finite_support tf roots -> Sem.monotonic_system tf ->
    exists fuel final, N.solve_fuel fuel tf roots = Some final /\ least_final_state tf roots final.
  Proof. exact (@Internal.total_least_solution tf roots). Qed.
End LeastSolutionMake.

Module Make (V : VAR) (D : DOMAIN) (WN : WIDEN_NARROW D).
  Module Policy := Precision.Make V D WN.
  Module U := Policy.U.
  Module WithLaws (DL : DOMAIN_LAWS D) (WNL : WIDEN_NARROW_LAWS D WN)
    (WS : WIDEN_STABILITY D WN)
    (UL : UPDATE_LAWS V D U).
    Module Lawful := Policy.WithLaws DL WNL WS UL.
    Module WithCollections (S : SET V) (M : MAP V) (Features : Core.FEATURES)
      (SL : SET_LAWS V S) (ML : MAP_LAWS V M).
      Module Internal := Lawful.WithCollections S M Features SL ML.
      Module R := Internal.R.
      Module N := Internal.N.
      Module Sem := PublicView.Make V D R.ConstraintSystem Internal.Sem.
      Module Spec := Specification.FinalState V D M R.ConstraintSystem Sem Internal.B.Store.
      Include Spec.
      Theorem successful_run_fixed : Features.recompute_controlled = true ->
        forall fuel tf roots final, Sem.monotonic_system tf ->
        N.solve_fuel fuel tf roots = Some final -> Spec.narrowing_fixed_with WN.narrow
          (fun final owner direct => D.join direct (R.aggregate final owner)) tf final.
      Proof.
        intros Hon fuel tf roots final Hmono Hrun.
        eapply Internal.Spec.fixed_to_model; [intros; reflexivity |].
        exact (@Internal.successful_run_fixed Hon fuel tf roots final Hmono Hrun).
      Qed.
      Theorem monotonic_avoids_fallback tf roots :
        Sem.monotonic_system tf ->
        Specification.avoids_fallback (N.next_config tf) (R.initial_config roots)
          Internal.owner_phases U.Widen.
      Proof. exact (@Internal.public_avoids_fallback tf roots). Qed.
      Theorem total_correct_and_fixed tf roots :
        Features.recompute_controlled = true -> Sem.finite_support tf roots ->
        Sem.monotonic_system tf ->
        exists fuel final, N.solve_fuel fuel tf roots = Some final /\
          correct_final_state tf roots final /\ Spec.narrowing_fixed_with WN.narrow
          (fun final owner direct => D.join direct (R.aggregate final owner)) tf final.
      Proof.
        intros Hon Hsupport Hmono.
        destruct (@Internal.total_correct_and_fixed tf roots Hon Hsupport Hmono)
          as [fuel [final [Hrun [Hcorrect _]]]].
        exists fuel, final; split; [exact Hrun |split; [exact Hcorrect |]].
        eapply successful_run_fixed; eauto.
      Qed.
    End WithCollections.
  End WithLaws.
End Make.

