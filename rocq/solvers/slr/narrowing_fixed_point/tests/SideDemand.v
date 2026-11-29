From Stdlib Require Import List.
From TcSolvers Require Import common.instances.Chain solvers.slr.narrowing_fixed_point.Theorems.
Import ListNotations.
Set Implicit Arguments.

Module R := Theorems.Instances.Least.R.
Module E := Chain.
Module N := Theorems.Instances.Least.N.

(** Reaching a bottom side target must evaluate its RHS, including further
    bottom side events. A self-target is already demanded and must not loop. *)
Definition tf owner : R.ConstraintSystem.rhs :=
  match owner with
  | 0 => R.ConstraintSystem.Side 0 E.D.Bot
      (R.ConstraintSystem.Side 1 E.D.Bot (R.ConstraintSystem.Ret E.D.Bot))
  | 1 => R.ConstraintSystem.Side 2 E.D.Bot (R.ConstraintSystem.Ret E.D.One)
  | _ => R.ConstraintSystem.Ret E.D.Two
  end.
Definition final := R.cfg_state (N.run_fuel 100 tf (R.initial_config [0])).
Example successful : N.solve_fuel 100 tf [0] = Some final.
Proof. vm_compute. reflexivity. Qed.
Example demanded_target_rhs_values :
  E.M.lookup (R.sigma final) 0 = Some E.D.Bot /\
  E.M.lookup (R.sigma final) 1 = Some E.D.One /\
  E.M.lookup (R.sigma final) 2 = Some E.D.Two.
Proof. vm_compute. repeat split; reflexivity. Qed.
Example returned_partial_post_solution : Theorems.Instances.Least.Internal.B.PartialSpec.correct_final_state tf [0] final.
Proof. exact (@Theorems.Instances.Least.Internal.successful_run_partial_correct 100 tf [0] final successful). Qed.
Print Assumptions Theorems.Instances.Least.Internal.successful_run_partial_correct.


Print Assumptions Theorems.Instances.FixedCells.successful_run_fixedpoint.
Print Assumptions Theorems.Instances.FixedCells.total_correct_and_fixed.
Print Assumptions Theorems.Instances.FixedCells.successful_values_correct.

(** A demanded bottom-valued owner still executes its non-bottom side effect. *)
Definition effect_tf owner : R.ConstraintSystem.rhs :=
  match owner with
  | 0 => R.ConstraintSystem.Side 1 E.D.Bot (R.ConstraintSystem.Ret E.D.Bot)
  | 1 => R.ConstraintSystem.Side 2 E.D.Two (R.ConstraintSystem.Ret E.D.Bot)
  | _ => R.ConstraintSystem.Ret E.D.One
  end.
Definition effect_final := R.cfg_state (N.run_fuel 150 effect_tf (R.initial_config [0])).
Example effect_successful : N.solve_fuel 150 effect_tf [0] = Some effect_final.
Proof. vm_compute. reflexivity. Qed.
Example bottom_owner_emits_nonbottom_effect :
  E.M.lookup (R.sigma effect_final) 0 = Some E.D.Bot /\
  E.M.lookup (R.sigma effect_final) 1 = Some E.D.Bot /\
  E.M.lookup (R.sigma effect_final) 2 = Some E.D.Two.
Proof. vm_compute. repeat split; reflexivity. Qed.
Example effect_result_partial_post_solution : Theorems.Instances.Least.Internal.B.PartialSpec.correct_final_state effect_tf [0] effect_final.
Proof. exact (@Theorems.Instances.Least.Internal.successful_run_partial_correct 150 effect_tf [0] effect_final effect_successful). Qed.
