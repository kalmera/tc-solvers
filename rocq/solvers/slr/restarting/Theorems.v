From TcSolvers Require Export common.Specification solvers.slr.common.DiscoveryOrderLaws
  solvers.slr.restarting.Restarting.
From TcSolvers Require Import
  solvers.slr.restarting.proofs.Proofs
  solvers.slr.restarting.proofs.Leastness
  solvers.slr.restarting.proofs.Precision.
Set Implicit Arguments.

Module Correctness (V : VAR) (D : DOMAIN) (U : UPDATE V D)
  (S : SET V) (M : MAP V) (Rk : DISCOVERY_ORDER V)
  (Features : Restarting.FEATURES)
  (RankLaws : STABLE_DISCOVERY_ORDER_LAWS V Rk)
  (RankFinite : FINITE_DISCOVERY_ORDER_LAWS V Rk RankLaws)
  (DL : DOMAIN_LAWS D) (UL : UPDATE_LAWS V D U)
  (SL : SET_LAWS V S) (ML : MAP_LAWS V M).
  Module Internal := Proofs.Make V D U S M Rk Features RankLaws RankFinite DL UL SL ML.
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
  Proof. exact (@Internal.successful_run_partial_correct fuel tf roots final). Qed.

  Theorem total_correct tf roots : Finite tf roots ->
    exists fuel final, R.solve_fuel fuel tf roots = Some final /\
      Sem.post_solution tf roots (valuation final).
  Proof. exact (@Internal.public_total_correct tf roots). Qed.
End Correctness.

Module Leastness (V : VAR) (D : DOMAIN) (U : UPDATE V D)
  (S : SET V) (M : MAP V) (Ranks : DISCOVERY_ORDER V)
  (Features : Restarting.FEATURES)
  (RL : STABLE_DISCOVERY_ORDER_LAWS V Ranks)
  (RF : FINITE_DISCOVERY_ORDER_LAWS V Ranks RL)
  (DL : DOMAIN_LAWS D) (UL : UPDATE_LAWS V D U)
  (UBL : UPPER_BOUND_UPDATE_LAWS V D U)
  (SL : SET_LAWS V S) (ML : MAP_LAWS V M).
  Module Internal :=
    TcSolvers.solvers.slr.restarting.proofs.Leastness.Make
      V D U S M Ranks Features RL RF DL UL UBL SL ML.
  Module R := Internal.R.
  Module Sem := Internal.Sem.Public.
  Local Notation valuation := (fun final x => M.lookup (R.sigma final) x).

  Theorem successful_run_least fuel tf roots final : Sem.monotonic_system tf ->
    R.solve_fuel fuel tf roots = Some final ->
    Sem.least_solution tf roots (valuation final).
  Proof. exact (@Internal.successful_run_least fuel tf roots final). Qed.

  Definition Finite := Internal.B.Run.Finite.

  Lemma finite_of_structural_support tf roots :
    Sem.structural_support tf roots -> Finite tf roots.
  Proof. exact (@Internal.B.finite_of_structural_support tf roots). Qed.

  Theorem total_least_solution tf roots : Finite tf roots -> Sem.monotonic_system tf ->
    exists fuel final, R.solve_fuel fuel tf roots = Some final /\
      Sem.least_solution tf roots (valuation final).
  Proof. exact (@Internal.total_least_solution tf roots). Qed.
End Leastness.

Module Precision (V : VAR) (D : DOMAIN) (WN : WIDEN_NARROW D).
  Module Policy :=
    TcSolvers.solvers.slr.restarting.proofs.Precision.Make
      V D WN.
  Module U := Policy.U.
  Module WithLaws (DL : DOMAIN_LAWS D) (WNL : NARROWING_LAWS D WN)
    (UL : UPDATE_LAWS V D U).
    Module Lawful := Policy.WithLaws DL WNL UL.
    Module WithCollections (S : SET V) (M : MAP V) (Features : Restarting.FEATURES)
      (SL : SET_LAWS V S) (ML : MAP_LAWS V M).
      Module Internal := Lawful.WithCollections S M Features SL ML.
      Module R := Internal.R.
      Module Sem := Internal.Sem.Public.
      Local Notation valuation := (fun final x => M.lookup (R.sigma final) x).

      Theorem successful_run_fixed : Features.recompute_controlled = true ->
        forall fuel tf roots final, Sem.monotonic_system tf ->
        Sem.no_side_effects tf ->
        R.solve_fuel fuel tf roots = Some final ->
        Sem.narrowing_fixed WN.narrow tf (valuation final).
      Proof. exact (@Internal.successful_run_model_fixed). Qed.

      Theorem ordinary_avoids_fallback tf roots :
        Sem.monotonic_system tf ->
        Sem.no_side_effects tf ->
        Specification.avoids_fallback (R.next_config tf) (R.initial_config roots)
          Internal.owner_phases U.Widen.
      Proof. exact (@Internal.public_avoids_fallback tf roots). Qed.

      Definition Finite := Internal.Internal.Run.Finite.

      Lemma finite_of_structural_support tf roots :
        Sem.structural_support tf roots -> Finite tf roots.
      Proof. exact (@Internal.Internal.finite_of_structural_support tf roots). Qed.

      Theorem total_fixed tf roots :
        Features.recompute_controlled = true -> Finite tf roots ->
        Sem.monotonic_system tf ->
        Sem.no_side_effects tf ->
        exists fuel final, R.solve_fuel fuel tf roots = Some final /\
          Sem.post_solution tf roots (valuation final) /\
          Sem.narrowing_fixed WN.narrow tf (valuation final).
      Proof. exact (@Internal.total_model_fixed tf roots). Qed.
    End WithCollections.
  End WithLaws.
End Precision.

