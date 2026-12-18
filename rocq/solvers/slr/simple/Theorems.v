From TcSolvers Require Export common.Specification solvers.slr.common.DiscoveryOrderLaws
  solvers.slr.simple.Simple.
From TcSolvers Require Import
  solvers.slr.simple.proofs.Correctness
  solvers.slr.simple.proofs.Leastness.
Set Implicit Arguments.

Module Correctness
  (V : VAR) (D : DOMAIN) (U : UPDATE V D)
  (S : SET V) (M : MAP V)
  (Rk : DISCOVERY_ORDER V)
  (RankLaws : STABLE_DISCOVERY_ORDER_LAWS V Rk)
  (RankFinite : FINITE_DISCOVERY_ORDER_LAWS V Rk RankLaws)
  (DL : DOMAIN_LAWS D)
  (UL : UPDATE_LAWS V D U)
  (SL : SET_LAWS V S) (ML : MAP_LAWS V M).

  Module Internal :=
    TcSolvers.solvers.slr.simple.proofs.Correctness.Make
      V D U S M Rk RankLaws RankFinite DL UL SL ML.
  Module R := Internal.R.
  Module Sem := Internal.Sem.Public.
  Local Notation valuation := (fun final x => M.lookup (R.sigma final) x).

  Definition current_target (c : R.config) :=
    match R.cfg_control c with
    | R.RunRhs _ (R.ConstraintSystem.Get x _) _
    | R.RunRhs _ (R.ConstraintSystem.Side x _ _) _
    | R.RunRhs _ (R.ConstraintSystem.Spawn x _) _ => Some x
    | _ => None
    end.
  Definition seen := Specification.seen R.next_config R.initial_config current_target.
  Definition Finite := Specification.Finite R.next_config R.initial_config current_target.
  Definition Terminates := Specification.Terminates R.next_config R.initial_config R.terminal_state.

  Lemma finite_of_structural_support tf roots :
    Sem.structural_support tf roots -> Finite tf roots.
  Proof. exact (@Internal.finite_of_structural_support tf roots). Qed.

  Theorem termination tf roots : Finite tf roots -> Terminates tf roots.
  Proof. exact (@Internal.termination tf roots). Qed.

  Theorem fuel_stable fuel extra tf roots final :
    R.solve_fuel fuel tf roots = Some final ->
    R.solve_fuel (fuel + extra) tf roots = Some final.
  Proof. exact (@Internal.solve_fuel_stable fuel extra tf roots final). Qed.

  Theorem successful_run_correct fuel tf roots final :
    R.solve_fuel fuel tf roots = Some final ->
    Sem.post_solution tf roots (valuation final).
  Proof. exact (@Internal.solve_fuel_partial_correct fuel tf roots final). Qed.

  Theorem total_correct tf roots : Finite tf roots ->
    exists fuel final, R.solve_fuel fuel tf roots = Some final /\
      Sem.post_solution tf roots (valuation final).
  Proof. exact (@Internal.public_total_correct tf roots). Qed.
End Correctness.

Module Leastness (V : VAR) (D : DOMAIN) (U : UPDATE V D)
  (S : SET V) (M : MAP V) (Rk : DISCOVERY_ORDER V)
  (RL : STABLE_DISCOVERY_ORDER_LAWS V Rk)
  (RF : FINITE_DISCOVERY_ORDER_LAWS V Rk RL)
  (DL : DOMAIN_LAWS D) (UL : UPDATE_LAWS V D U)
  (UBL : UPPER_BOUND_UPDATE_LAWS V D U)
  (SL : SET_LAWS V S) (ML : MAP_LAWS V M).
  Module Internal :=
    TcSolvers.solvers.slr.simple.proofs.Leastness.Make
      V D U S M Rk RL RF DL UL UBL SL ML.
  Module R := Internal.R.
  Module Sem := Internal.Sem.Public.
  Local Notation valuation := (fun final x => M.lookup (R.sigma final) x).

  Theorem successful_run_least fuel tf roots final : Sem.monotonic_system tf ->
    R.solve_fuel fuel tf roots = Some final ->
    Sem.least_solution tf roots (valuation final).
  Proof. exact (@Internal.successful_run_least fuel tf roots final). Qed.

  Definition Finite := Internal.L.Total.Run.Finite.

  Lemma finite_of_structural_support tf roots :
    Sem.structural_support tf roots -> Finite tf roots.
  Proof. exact (@Internal.L.Total.finite_of_structural_support tf roots). Qed.

  Theorem total_least_solution tf roots : Finite tf roots -> Sem.monotonic_system tf ->
    exists fuel final, R.solve_fuel fuel tf roots = Some final /\
      Sem.least_solution tf roots (valuation final).
  Proof. exact (@Internal.total_least_solution tf roots). Qed.
End Leastness.
