(** Public-interface audit of the paper's store-returning contract.
    The proofs use only the public functors, without their internal proofs.
    Module parameters deliberately expose every standing client law.
    Store-returning correctness, leastness, and fuel stability are derived here
    from the canonical state-returning interface. *)
From TcSolvers Require Import common.Specification common.JoinUpdate
  solvers.slr.common.DiscoveryOrderLaws
  solvers.slr.simple.Theorems solvers.slr.restarting.Theorems
  solvers.slr.narrowing_fixed_point.Theorems.
Set Implicit Arguments.

Module Simple (V : VAR) (D : DOMAIN) (U : UPDATE V D)
  (S : SET V) (M : MAP V) (Ranks : DISCOVERY_ORDER V)
  (RL : STABLE_DISCOVERY_ORDER_LAWS V Ranks)
  (RF : FINITE_DISCOVERY_ORDER_LAWS V Ranks RL)
  (DL : DOMAIN_LAWS D) (UL : UPDATE_LAWS V D U)
  (SL : SET_LAWS V S) (ML : MAP_LAWS V M).
Module Public := TcSolvers.solvers.slr.simple.Theorems.Correctness V D U S M Ranks RL RF DL UL SL ML.
Theorem paper_total_correct tf roots : Public.Sem.finite_support tf roots ->
  exists fuel values, Public.R.solve_values_fuel fuel tf roots = Some values /\
    Public.Sem.post_solution tf roots (fun x => M.lookup values x).
Proof.
  intro Hsupport; destruct (Public.total_correct Hsupport) as [fuel [final [Hrun Hpost]]].
  exists fuel, (Public.R.sigma final); split.
  - unfold Public.R.solve_values_fuel; now rewrite Hrun.
  - exact Hpost.
Qed.
Theorem paper_successful_correct fuel tf roots values :
  Public.R.solve_values_fuel fuel tf roots = Some values ->
  Public.Sem.post_solution tf roots (fun x => M.lookup values x).
Proof.
  intro Hrun; unfold Public.R.solve_values_fuel in Hrun.
  destruct (Public.R.solve_fuel fuel tf roots) as [final|] eqn:Hfinal;
    [|discriminate].
  inversion Hrun; subst values.
  exact (@Public.successful_run_correct fuel tf roots final Hfinal).
Qed.
Theorem paper_fuel_stable fuel extra tf roots values :
  Public.R.solve_values_fuel fuel tf roots = Some values ->
  Public.R.solve_values_fuel (fuel + extra) tf roots = Some values.
Proof.
  unfold Public.R.solve_values_fuel.
  destruct (Public.R.solve_fuel fuel tf roots) as [final|] eqn:Hfinal;
    [|discriminate].
  rewrite (@Public.fuel_stable fuel extra tf roots final Hfinal).
  exact (fun H => H).
Qed.

Module Least (UBL : UPPER_BOUND_UPDATE_LAWS V D U).
Module Public := TcSolvers.solvers.slr.simple.Theorems.Leastness V D U S M Ranks RL RF DL UL UBL SL ML.
Theorem paper_total_least tf roots : Public.Sem.finite_support tf roots -> Public.Sem.monotonic_system tf ->
  exists fuel values, Public.R.solve_values_fuel fuel tf roots = Some values /\
    Public.Sem.least_solution tf roots (fun x => M.lookup values x).
Proof.
  intros Hsupport Hmono; destruct (Public.total_least_solution Hsupport Hmono) as [fuel [final [Hrun Hleast]]].
  exists fuel, (Public.R.sigma final); split.
  - unfold Public.R.solve_values_fuel; now rewrite Hrun.
  - exact Hleast.
Qed.
Theorem paper_successful_least fuel tf roots values : Public.Sem.monotonic_system tf ->
  Public.R.solve_values_fuel fuel tf roots = Some values ->
  Public.Sem.least_solution tf roots (fun x => M.lookup values x).
Proof.
  intros Hmono Hrun; unfold Public.R.solve_values_fuel in Hrun.
  destruct (Public.R.solve_fuel fuel tf roots) as [final|] eqn:Hfinal;
    [|discriminate].
  inversion Hrun; subst values.
  exact (@Public.successful_run_least fuel tf roots final Hmono Hfinal).
Qed.
End Least.
End Simple.

Module Restarting (V : VAR) (D : DOMAIN) (U : UPDATE V D)
  (S : SET V) (M : MAP V) (Ranks : DISCOVERY_ORDER V)
  (Features : TcSolvers.solvers.slr.restarting.Restarting.FEATURES)
  (RL : STABLE_DISCOVERY_ORDER_LAWS V Ranks)
  (RF : FINITE_DISCOVERY_ORDER_LAWS V Ranks RL)
  (DL : DOMAIN_LAWS D) (UL : UPDATE_LAWS V D U)
  (SL : SET_LAWS V S) (ML : MAP_LAWS V M).
Module Public := TcSolvers.solvers.slr.restarting.Theorems.Correctness V D U S M Ranks Features RL RF DL UL SL ML.
Theorem paper_total_correct tf roots : Public.Sem.finite_support tf roots ->
  exists fuel values, Public.R.solve_values_fuel fuel tf roots = Some values /\
    Public.Sem.post_solution tf roots (fun x => M.lookup values x).
Proof.
  intro Hsupport; destruct (Public.total_correct Hsupport) as [fuel [final [Hrun Hpost]]].
  exists fuel, (Public.R.sigma final); split.
  - unfold Public.R.solve_values_fuel; now rewrite Hrun.
  - exact Hpost.
Qed.
Theorem paper_successful_correct fuel tf roots values :
  Public.R.solve_values_fuel fuel tf roots = Some values ->
  Public.Sem.post_solution tf roots (fun x => M.lookup values x).
Proof.
  intro Hrun; unfold Public.R.solve_values_fuel in Hrun.
  destruct (Public.R.solve_fuel fuel tf roots) as [final|] eqn:Hfinal;
    [|discriminate].
  inversion Hrun; subst values.
  exact (@Public.successful_run_correct fuel tf roots final Hfinal).
Qed.
Theorem paper_fuel_stable fuel extra tf roots values :
  Public.R.solve_values_fuel fuel tf roots = Some values ->
  Public.R.solve_values_fuel (fuel + extra) tf roots = Some values.
Proof.
  unfold Public.R.solve_values_fuel.
  destruct (Public.R.solve_fuel fuel tf roots) as [final|] eqn:Hfinal;
    [|discriminate].
  rewrite (@Public.fuel_stable fuel extra tf roots final Hfinal).
  exact (fun H => H).
Qed.

Module Least (UBL : UPPER_BOUND_UPDATE_LAWS V D U).
Module Public := TcSolvers.solvers.slr.restarting.Theorems.Leastness V D U S M Ranks Features RL RF DL UL UBL SL ML.
Theorem paper_total_least tf roots : Public.Sem.finite_support tf roots -> Public.Sem.monotonic_system tf ->
  exists fuel values, Public.R.solve_values_fuel fuel tf roots = Some values /\
    Public.Sem.least_solution tf roots (fun x => M.lookup values x).
Proof.
  intros Hsupport Hmono; destruct (Public.total_least_solution Hsupport Hmono) as [fuel [final [Hrun Hleast]]].
  exists fuel, (Public.R.sigma final); split.
  - unfold Public.R.solve_values_fuel; now rewrite Hrun.
  - exact Hleast.
Qed.
Theorem paper_successful_least fuel tf roots values : Public.Sem.monotonic_system tf ->
  Public.R.solve_values_fuel fuel tf roots = Some values ->
  Public.Sem.least_solution tf roots (fun x => M.lookup values x).
Proof.
  intros Hmono Hrun; unfold Public.R.solve_values_fuel in Hrun.
  destruct (Public.R.solve_fuel fuel tf roots) as [final|] eqn:Hfinal;
    [|discriminate].
  inversion Hrun; subst values.
  exact (@Public.successful_run_least fuel tf roots final Hmono Hfinal).
Qed.
End Least.
End Restarting.

Module Narrowing (V : VAR) (D : DOMAIN) (U : UPDATE V D)
  (S : SET V) (M : MAP V)
  (Features : TcSolvers.solvers.slr.narrowing_fixed_point.NarrowingFixedPoint.Core.FEATURES)
  (DL : DOMAIN_LAWS D) (UL : UPDATE_LAWS V D U)
  (SL : SET_LAWS V S) (ML : MAP_LAWS V M).
Module Public := TcSolvers.solvers.slr.narrowing_fixed_point.Theorems.Correctness V D U S M Features DL UL SL ML.
Theorem paper_total_correct tf roots : Public.Sem.finite_support tf roots ->
  exists fuel values, Public.N.solve_values_fuel fuel tf roots = Some values /\
    Public.Sem.post_solution tf roots (fun x => M.lookup values x).
Proof.
  intro Hsupport; destruct (Public.total_correct Hsupport) as [fuel [final [Hrun Hpost]]].
  exists fuel, (Public.R.sigma final); split.
  - unfold Public.N.solve_values_fuel; now rewrite Hrun.
  - exact Hpost.
Qed.
Theorem paper_successful_correct fuel tf roots values :
  Public.N.solve_values_fuel fuel tf roots = Some values ->
  Public.Sem.post_solution tf roots (fun x => M.lookup values x).
Proof.
  intro Hrun; unfold Public.N.solve_values_fuel in Hrun.
  destruct (Public.N.solve_fuel fuel tf roots) as [final|] eqn:Hfinal;
    [|discriminate].
  inversion Hrun; subst values.
  exact (@Public.successful_run_correct fuel tf roots final Hfinal).
Qed.
Theorem paper_fuel_stable fuel extra tf roots values :
  Public.N.solve_values_fuel fuel tf roots = Some values ->
  Public.N.solve_values_fuel (fuel + extra) tf roots = Some values.
Proof.
  unfold Public.N.solve_values_fuel.
  destruct (Public.N.solve_fuel fuel tf roots) as [final|] eqn:Hfinal;
    [|discriminate].
  rewrite (@Public.fuel_stable fuel extra tf roots final Hfinal).
  exact (fun H => H).
Qed.

Module Least (UBL : UPPER_BOUND_UPDATE_LAWS V D U).
Module Public := TcSolvers.solvers.slr.narrowing_fixed_point.Theorems.Leastness V D U S M Features DL UL UBL SL ML.
Theorem paper_total_least tf roots : Public.Sem.finite_support tf roots -> Public.Sem.monotonic_system tf ->
  exists fuel values, Public.N.solve_values_fuel fuel tf roots = Some values /\
    Public.Sem.least_solution tf roots (fun x => M.lookup values x).
Proof.
  intros Hsupport Hmono; destruct (Public.total_least_solution Hsupport Hmono) as [fuel [final [Hrun Hleast]]].
  exists fuel, (Public.R.sigma final); split.
  - unfold Public.N.solve_values_fuel; now rewrite Hrun.
  - exact Hleast.
Qed.
Theorem paper_successful_least fuel tf roots values : Public.Sem.monotonic_system tf ->
  Public.N.solve_values_fuel fuel tf roots = Some values ->
  Public.Sem.least_solution tf roots (fun x => M.lookup values x).
Proof.
  intros Hmono Hrun; unfold Public.N.solve_values_fuel in Hrun.
  destruct (Public.N.solve_fuel fuel tf roots) as [final|] eqn:Hfinal;
    [|discriminate].
  inversion Hrun; subst values.
  exact (@Public.successful_run_least fuel tf roots final Hmono Hfinal).
Qed.
End Least.
End Narrowing.
