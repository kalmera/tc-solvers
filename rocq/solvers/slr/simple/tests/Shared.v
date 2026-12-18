From TcSolvers Require Import common.tests.SideDemand common.tests.PartialLeastness
  solvers.slr.simple.tests.Clients.

Module JoinState. Definition t := JoinCorrect.R.state. End JoinState.
Module Demand.
  Include SideDemand.Make JoinCorrect.R.ConstraintSystem
    JoinCorrect.Internal.Sem.ConstraintSemantics JoinState JoinCorrect.
End Demand.
Example side_targets : Demand.cases (Demand.correct 100).
Proof. apply Demand.check. vm_compute. repeat split; reflexivity. Qed.

Module LeastState. Definition t := Least.R.state. End LeastState.
Module Partial.
  Include PartialLeastness.Make Least.R.ConstraintSystem
    Least.Internal.Sem LeastState Least.
End Partial.
Example partial_leastness : Partial.comparison_with_infinite_domain 150.
Proof. apply Partial.check. vm_compute. repeat split; reflexivity. Qed.

Print Assumptions Clients.Correct.total_correct.
Print Assumptions Clients.JoinCorrect.termination.
Print Assumptions Clients.JoinCorrect.successful_run_correct.
Print Assumptions Clients.JoinCorrect.total_correct.
Print Assumptions Clients.Least.successful_run_least.
Print Assumptions Clients.Least.total_least_solution.
