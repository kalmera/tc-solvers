From Stdlib Require Import List.
From TcSolvers Require Import common.instances.Chain solvers.slr.simple.Theorems.
Import ListNotations.
Set Implicit Arguments.

Module R := Theorems.Instances.Least.R.
Module E := Chain.

(** Reaching a bottom side target must evaluate its RHS, including further
    bottom side events. A self-target is already demanded and must not loop. *)
Definition tf owner : R.ConstraintSystem.rhs :=
  match owner with
  | 0 => R.ConstraintSystem.Side 0 E.D.Bot
      (R.ConstraintSystem.Side 1 E.D.Bot (R.ConstraintSystem.Ret E.D.Bot))
  | 1 => R.ConstraintSystem.Side 2 E.D.Bot (R.ConstraintSystem.Ret E.D.One)
  | _ => R.ConstraintSystem.Ret E.D.Two
  end.
Definition final := R.cfg_state (R.run_fuel 100 tf (R.initial_config [0])).
Example successful : R.solve_fuel 100 tf [0] = Some final.
Proof. vm_compute. reflexivity. Qed.
Example demanded_target_rhs_values :
  E.M.lookup (R.sigma final) 0 = Some E.D.Bot /\
  E.M.lookup (R.sigma final) 1 = Some E.D.One /\
  E.M.lookup (R.sigma final) 2 = Some E.D.Two.
Proof. vm_compute. repeat split; reflexivity. Qed.
Example returned_partial_post_solution : Theorems.Instances.Least.Internal.Total.PartialSpec.correct_final_state tf [0] final.
Proof. exact (@Theorems.Instances.Least.Internal.Total.solve_fuel_partial_correct 100 tf [0] final successful). Qed.
Print Assumptions Theorems.Instances.Least.Internal.Total.solve_fuel_partial_correct.
Print Assumptions Theorems.Instances.Least.Internal.Total.total_partial_correct.
