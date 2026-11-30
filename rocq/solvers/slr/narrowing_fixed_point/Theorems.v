From TcSolvers Require Export solvers.slr.narrowing_fixed_point.NarrowingFixedPoint.
From TcSolvers Require Import common.proofs.PublicView.
From Stdlib Require Import List.
From TcSolvers Require Export common.Specification common.BoxUpdate common.JoinUpdate
  solvers.slr.narrowing_fixed_point.proofs.Proofs
  solvers.slr.narrowing_fixed_point.proofs.PartialLeastness
  solvers.slr.narrowing_fixed_point.proofs.Precision.
Set Implicit Arguments.

(** Public correctness, leastness, fallback avoidance, and narrowing fixedness. *)
Module Correctness (V : VAR) (D : DOMAIN) (U : UPDATE V D)
  (S : SET V) (M : MAP V) (Features : Core.FEATURES)
  (DL : DOMAIN_LAWS D) (UL : UPDATE_LAWS V D U)
  (SL : SET_LAWS V S) (ML : MAP_LAWS V M).
  Module Internal := Proofs.Make V D U S M Features DL UL SL ML.
  Module Sem := PublicView.Make V D Internal.R.ConstraintSystem Internal.Sem.
  Module R := Internal.R.
  Module N := Internal.N.
  Module PartialSpec := Internal.B.PartialSpec.
  Module Spec := Internal.B.PartialSpec.
  Include Spec.
  Definition terminates_to := Internal.terminates_to.
  Theorem semantic_termination : forall tf roots,
    Sem.finite_support tf roots -> exists final, terminates_to tf roots final.
  Proof.
    intros tf roots Hsupport.
    destruct (Internal.Sem.finite_support_constructor_witness Hsupport) as [finite _].
    exact (@Internal.semantic_termination tf roots finite).
  Qed.
  Theorem sufficient_fuel : forall tf roots, Sem.finite_support tf roots ->
    exists fuel final, N.solve_fuel fuel tf roots = Some final.
  Proof.
    intros tf roots Hsupport.
    destruct (Internal.Sem.finite_support_constructor_witness Hsupport) as [finite _].
    exact (@Internal.sufficient_fuel tf roots finite).
  Qed.
  Definition fuel_stable := @N.solve_fuel_stable.
  Definition values_fuel_stable := @N.solve_values_fuel_stable.

  Theorem successful_run_correct : forall fuel tf roots final,
    N.solve_fuel fuel tf roots = Some final -> correct_final_state tf roots final.
  Proof. exact Internal.successful_run_partial_correct. Qed.
  Theorem successful_values_correct : forall fuel tf roots values,
    N.solve_values_fuel fuel tf roots = Some values ->
    Sem.post_solution tf roots (fun x => M.lookup values x).
  Proof.
    intros fuel tf roots values Hrun; unfold N.solve_values_fuel in Hrun.
    destruct (N.solve_fuel fuel tf roots) as [final |] eqn:Hfinal; [|discriminate].
    inversion Hrun; subst values; exact (@successful_run_correct fuel tf roots final Hfinal).
  Qed.

  Corollary total_correct : forall tf roots, Sem.finite_support tf roots ->
    exists fuel final, N.solve_fuel fuel tf roots = Some final /\ correct_final_state tf roots final.
  Proof.
    intros tf roots Hsupport; destruct (sufficient_fuel Hsupport) as [fuel [final Hrun]].
    exists fuel, final; split; [exact Hrun |exact (@successful_run_correct fuel tf roots final Hrun)].
  Qed.
End Correctness.

(** Expose precision results directly to share their machine instance. *)
Module Make := Precision.Make.



(** Strong leastness for arbitrary candidate partial valuations. *)
Module LeastSolutionMake := PartialLeastness.Make.

(** Concrete public instances, retained for existing clients. *)

