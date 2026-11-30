From TcSolvers Require Import solvers.slr.simple.tests.Clients solvers.slr.restarting.tests.Clients.
From TcSolvers Require Import solvers.slr.narrowing_fixed_point.tests.Clients.
From Stdlib Require Import List.
From TcSolvers Require Import common.instances.Chain
  solvers.slr.simple.Theorems solvers.slr.restarting.Theorems
  solvers.slr.narrowing_fixed_point.Theorems.
Import ListNotations.
Set Implicit Arguments.

(** A root spawns a reader, the reader spawns a child, and the child spawns
    the already materialized reader. These cover recursive and already materialized spawns. *)
Module Simple.
  Module E := Chain.
  Module R := TcSolvers.solvers.slr.simple.tests.Clients.Correct.R.
  Module Sem := TcSolvers.solvers.slr.simple.tests.Clients.Correct.Sem.
  Module Run := R.
  Definition tf owner : R.ConstraintSystem.rhs :=
    match owner with
    | 0 => R.ConstraintSystem.Spawn 1 (R.ConstraintSystem.Ret E.D.One)
    | 1 => R.ConstraintSystem.Get 0
        (fun value => R.ConstraintSystem.Spawn 2 (R.ConstraintSystem.Ret value))
    | _ => R.ConstraintSystem.Spawn 1 (R.ConstraintSystem.Ret E.D.Two)
    end.
  Definition final := R.cfg_state (Run.run_fuel 300 tf (R.initial_config [0])).
  Example successful : Run.solve_fuel 300 tf [0] = Some final.
  Proof. vm_compute. reflexivity. Qed.
  Example spawned_descendants_solved : TcSolvers.solvers.slr.simple.tests.Clients.Correct.Internal.PartialSpec.solved final 1 /\ TcSolvers.solvers.slr.simple.tests.Clients.Correct.Internal.PartialSpec.solved final 2.
  Proof. vm_compute. split; eexists; reflexivity. Qed.
  Example spawn_closed_result : TcSolvers.solvers.slr.simple.tests.Clients.Correct.Internal.PartialSpec.correct_final_state tf [0] final.
  Proof. exact (@TcSolvers.solvers.slr.simple.tests.Clients.Correct.successful_run_correct 300 tf [0] final successful). Qed.
  Example spawned_descendants_satisfied :
    TcSolvers.solvers.slr.simple.tests.Clients.Correct.Internal.PartialSpec.owner_post_solution tf final 1 /\ TcSolvers.solvers.slr.simple.tests.Clients.Correct.Internal.PartialSpec.owner_post_solution tf final 2.
  Proof.
    split; eapply TcSolvers.solvers.slr.simple.tests.Clients.Correct.Internal.PartialSpec.correct_owner; [exact spawn_closed_result |exact (proj1 spawned_descendants_solved)
      |exact spawn_closed_result |exact (proj2 spawned_descendants_solved)].
  Qed.

End Simple.

Module Restarting.
  Module E := Chain.
  Module R := TcSolvers.solvers.slr.restarting.tests.Clients.Correct.R.
  Module Sem := TcSolvers.solvers.slr.restarting.tests.Clients.Correct.Sem.
  Module Run := R.
  Definition tf owner : R.ConstraintSystem.rhs :=
    match owner with
    | 0 => R.ConstraintSystem.Spawn 1 (R.ConstraintSystem.Ret E.D.One)
    | 1 => R.ConstraintSystem.Get 0
        (fun value => R.ConstraintSystem.Spawn 2 (R.ConstraintSystem.Ret value))
    | _ => R.ConstraintSystem.Spawn 1 (R.ConstraintSystem.Ret E.D.Two)
    end.
  Definition final := R.cfg_state (Run.run_fuel 300 tf (R.initial_config [0])).
  Example successful : Run.solve_fuel 300 tf [0] = Some final.
  Proof. vm_compute. reflexivity. Qed.
  Example spawned_descendants_solved : TcSolvers.solvers.slr.restarting.tests.Clients.Correct.Internal.PartialSpec.solved final 1 /\ TcSolvers.solvers.slr.restarting.tests.Clients.Correct.Internal.PartialSpec.solved final 2.
  Proof. vm_compute. split; eexists; reflexivity. Qed.
  Example spawn_closed_result : TcSolvers.solvers.slr.restarting.tests.Clients.Correct.Internal.PartialSpec.correct_final_state tf [0] final.
  Proof. exact (@TcSolvers.solvers.slr.restarting.tests.Clients.Correct.successful_run_correct 300 tf [0] final successful). Qed.
  Example spawned_descendants_satisfied :
    TcSolvers.solvers.slr.restarting.tests.Clients.Correct.Internal.PartialSpec.owner_post_solution tf final 1 /\ TcSolvers.solvers.slr.restarting.tests.Clients.Correct.Internal.PartialSpec.owner_post_solution tf final 2.
  Proof.
    split; eapply TcSolvers.solvers.slr.restarting.tests.Clients.Correct.Internal.PartialSpec.correct_owner; [exact spawn_closed_result |exact (proj1 spawned_descendants_solved)
      |exact spawn_closed_result |exact (proj2 spawned_descendants_solved)].
  Qed.
End Restarting.

Module Narrowing.
  Module C.
    Include TcSolvers.solvers.slr.narrowing_fixed_point.Theorems.Correctness
      Chain.V Chain.D Chain.U Chain.S Chain.M Core.AllEnabledFeatures
      Chain.DL Chain.UL Chain.SL Chain.ML.
  End C.
  Module E := Chain.
  Module R := C.R.
  Module Sem := C.Sem.
  Module Run := C.N.
  Definition tf owner : R.ConstraintSystem.rhs :=
    match owner with
    | 0 => R.ConstraintSystem.Spawn 1 (R.ConstraintSystem.Ret E.D.One)
    | 1 => R.ConstraintSystem.Get 0
        (fun value => R.ConstraintSystem.Spawn 2 (R.ConstraintSystem.Ret value))
    | _ => R.ConstraintSystem.Spawn 1 (R.ConstraintSystem.Ret E.D.Two)
    end.
  Definition final := R.cfg_state (Run.run_fuel 300 tf (R.initial_config [0])).
  Example successful : Run.solve_fuel 300 tf [0] = Some final.
  Proof. vm_compute. reflexivity. Qed.
  Example spawned_descendants_solved : C.Internal.B.PartialSpec.solved final 1 /\ C.Internal.B.PartialSpec.solved final 2.
  Proof. vm_compute. split; eexists; reflexivity. Qed.
  Example spawn_closed_result : C.Internal.B.PartialSpec.correct_final_state tf [0] final.
  Proof. exact (@C.successful_run_correct 300 tf [0] final successful). Qed.
  Example spawned_descendants_satisfied :
    C.Internal.B.PartialSpec.owner_post_solution tf final 1 /\ C.Internal.B.PartialSpec.owner_post_solution tf final 2.
  Proof.
    split; eapply C.Internal.B.PartialSpec.correct_owner; [exact spawn_closed_result |exact (proj1 spawned_descendants_solved)
      |exact spawn_closed_result |exact (proj2 spawned_descendants_solved)].
  Qed.
End Narrowing.

