From TcSolvers Require Import common.proofs.PublicView.
From Stdlib Require Import List.
From TcSolvers Require Import
  common.proofs.State
  common.Specification
  solvers.slr.common.DiscoveryOrderLaws
  common.JoinUpdate
  solvers.slr.simple.proofs.Correctness
  solvers.slr.simple.proofs.Numerical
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
  Module Sem := PublicView.Make V D Internal.R.ConstraintSystem Internal.Sem.
  Module R := Internal.R.

  Module PartialSpec := Internal.PartialSpec.
  Module Spec := Internal.PartialSpec.
  Include Spec.

  Definition terminates_to := Internal.Sem.terminates_to.

  Theorem semantic_termination : forall tf roots,
    Sem.finite_support tf roots -> exists final, terminates_to tf roots final.
  Proof.
    intros tf roots Hsupport.
    destruct (Internal.Sem.finite_support_constructor_witness Hsupport) as [finite _].
    exact (@Internal.solver_terminates tf roots finite).
  Qed.

  Definition fuel_stable := @Internal.solve_fuel_stable.
  Definition values_fuel_stable := @Internal.solve_values_fuel_stable.

  Theorem sufficient_fuel : forall tf roots,
    Sem.finite_support tf roots ->
    exists fuel final, R.solve_fuel fuel tf roots = Some final.
  Proof.
    intros tf roots Hsupport.
    destruct (Internal.Sem.finite_support_constructor_witness Hsupport) as [finite _].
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



(** Strong comparison orders both domains and values. Candidates are arbitrary
    partial valuations; finite support is used only to obtain a successful run. *)
Module LeastSolutionMake := PartialLeastness.Make.

(** Concrete audits discharge the module laws; the theorems above remain generic. *)


