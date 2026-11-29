From Stdlib Require Import List.
From TcSolvers Require Import
  common.SolverSpecifications
  common.instances.Chain
  common.Assumptions
  solvers.slr.common.DiscoveryOrderLaws
  common.FiniteHeight
  solvers.slr.simple.proofs.Correctness
  solvers.slr.simple.proofs.LeastSolutionProof
  solvers.slr.simple.proofs.PartialLeastness.

Set Implicit Arguments.

Module Make
  (V : VAR) (D : DOMAIN) (U : UPDATE V D)
  (S : SET V) (M : MAP V)
  (Rk : DISCOVERY_ORDER V)
  (RankLaws : STABLE_DISCOVERY_ORDER_LAWS V Rk)
  (RankFinite : FINITE_DISCOVERY_ORDER_LAWS V Rk RankLaws)
  (DL : DOMAIN_LAWS D)
  (UL : UPDATE_LAWS V D U)
  (SL : SET_LAWS V S) (ML : MAP_LAWS V M).

  Module Internal := Correctness.Make
    V D U S M Rk RankLaws RankFinite DL UL SL ML.
  Module Sem.
    Include Internal.Sem.ConstraintSemantics.
    Module R := Internal.R.
    Module ConstraintSyntax := R.ConstraintSystem.
    Definition step := Internal.Sem.step.
    Definition steps := Internal.Sem.steps.
    Definition StepsRefl := Internal.Sem.StepsRefl.
    Definition StepsStep := Internal.Sem.StepsStep.
    Definition quiescent := Internal.Sem.quiescent.
    Definition terminal_config := Internal.Sem.terminal_config.
    Definition terminates_to := Internal.Sem.terminates_to.
    Definition rhs_observes_spawns_supported := Internal.Sem.rhs_observes_spawns_supported.
  End Sem.
  Module R := Internal.R.

  Module PartialSpec := Internal.PartialSpec.
  Module LegacySpec := Internal.Spec.
  Module Spec := Internal.PartialSpec.
  Include Spec.

  Definition terminates_to := Sem.terminates_to.

  Theorem semantic_termination : forall tf roots,
    Sem.finite_support tf roots -> exists final, terminates_to tf roots final.
  Proof.
    intros tf roots Hsupport.
    destruct (Sem.finite_support_constructor_witness Hsupport) as [finite _].
    exact (@Internal.solver_terminates tf roots finite).
  Qed.

  Definition fuel_stable := @R.solve_fuel_stable.
  Definition values_fuel_stable := @R.solve_values_fuel_stable.

  Theorem sufficient_fuel : forall tf roots,
    Sem.finite_support tf roots ->
    exists fuel final, R.solve_fuel fuel tf roots = Some final.
  Proof.
    intros tf roots Hsupport.
    destruct (Sem.finite_support_constructor_witness Hsupport) as [finite _].
    exact (@Internal.sufficient_fuel tf roots finite).
  Qed.

  Theorem successful_run_correct : forall fuel tf roots final,
    R.solve_fuel fuel tf roots = Some final -> correct_final_state tf roots final.
  Proof. exact Internal.solve_fuel_partial_correct. Qed.

  Theorem successful_values_correct : forall fuel tf roots values,
    R.solve_values_fuel fuel tf roots = Some values ->
    Sem.post_solution tf roots (fun x => M.lookup values x).
  Proof.
    intros fuel tf roots values Hrun; unfold R.solve_values_fuel in Hrun.
    destruct (R.solve_fuel fuel tf roots) as [final |] eqn:Hfinal; [|discriminate].
    inversion Hrun; subst values; exact (@successful_run_correct fuel tf roots final Hfinal).
  Qed.

  Corollary total_correct : forall tf roots,
    Sem.finite_support tf roots ->
    exists fuel final, R.solve_fuel fuel tf roots = Some final /\
      correct_final_state tf roots final.
  Proof.
    intros tf roots finite.
    destruct (sufficient_fuel finite) as [fuel [final Hrun]].
    exists fuel, final. split; [exact Hrun |].
    exact (@successful_run_correct fuel tf roots final Hrun).
  Qed.
End Make.

Module LegacyLeastSolutionMake
  (V : VAR) (D : DOMAIN) (U : UPDATE V D)
  (S : SET V) (M : MAP V) (Rk : DISCOVERY_ORDER V)
  (RankLaws : STABLE_DISCOVERY_ORDER_LAWS V Rk)
  (RankFinite : FINITE_DISCOVERY_ORDER_LAWS V Rk RankLaws)
  (DL : DOMAIN_LAWS D) (UL : UPDATE_LAWS V D U)
  (UBL : UPPER_BOUND_UPDATE_LAWS V D U)
  (SL : SET_LAWS V S) (ML : MAP_LAWS V M).

  Module Internal := LeastSolutionProof.Make
    V D U S M Rk RankLaws RankFinite DL UL UBL SL ML.
  Module Sem := Internal.Sem.
  Module R := Internal.R.

  Module Strict := Internal.Strict.
  Definition source_strict_on :=
    Strict.source_strict_on Sem.observes_at Sem.observed_direct Sem.observed_sides.

  Theorem total_least_solution : forall tf roots (finite : Sem.finite_system tf roots),
    source_strict_on tf (Sem.support finite) roots ->
    Sem.system_monotone_on tf (Sem.support finite) ->
    exists fuel final, R.solve_fuel fuel tf roots = Some final /\
      Sem.least_solution_on tf (Sem.support finite) (R.sigma_value final).
  Proof.
    intros tf roots finite Hstrict Hmono.
    destruct (@Internal.Total.sufficient_fuel tf roots finite) as [fuel [final Hrun]].
    exists fuel, final. split; [exact Hrun |].
    exact (@Internal.solve_fuel_least_solution fuel tf roots finite final Hstrict Hmono Hrun).
  Qed.
End LegacyLeastSolutionMake.

(** Strong comparison orders both domains and values. Candidates are arbitrary
    partial valuations; finite support is used only to obtain a successful run. *)
Module LeastSolutionMake := PartialLeastness.Make.

(** Concrete audits discharge the module laws; the theorems above remain generic. *)
Module Instances.
  Module E := Chain.
  Module Rk := ListDiscoveryOrder E.V.
  Module RankLaws := ListDiscoveryOrderLaws E.V.
  Module RankFinite := ListFiniteDiscoveryOrderLaws E.V.
  Module Correct := Make E.V E.D E.U E.S E.M Rk
    RankLaws RankFinite E.DL E.UL E.SL E.ML.
  Module U := JoinUpdate E.V E.D.
  Module UL := JoinUpdateLaws E.V E.D E.DL E.Height.
  Module UBL := JoinUpdateUpperBoundLaws E.V E.D E.DL.
  Module Least := LeastSolutionMake E.V E.D U E.S E.M Rk
    RankLaws RankFinite E.DL UL UBL E.SL E.ML.
End Instances.

Goal True. idtac "SLR-TC_S total correctness proven with assumptions:". Abort.
Print Assumptions Instances.Correct.total_correct.

Goal True. idtac "SLR-TC_S leastness proven with assumptions:". Abort.
Print Assumptions Instances.Least.total_least_solution.
