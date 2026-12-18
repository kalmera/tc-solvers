From Stdlib Require Import List.
From TcSolvers Require Import solvers.slr.simple.tests.Clients.
Import ListNotations.

(** On its second evaluation, owner 0 emits bottom. The box narrows the
    contribution from Top to Three. Target 1 has no other reason to run again. *)
Module DecreasingSide.
  Module R := Clients.Correct.R.

  Definition tf owner : R.ConstraintSystem.rhs :=
    match owner with
    | 0 => R.ConstraintSystem.Get 0 (fun v =>
        R.ConstraintSystem.Side 1 (if E.D.leq v E.D.Bot then E.D.Top else E.D.Bot)
          (R.ConstraintSystem.Ret E.D.Top))
    | _ => R.ConstraintSystem.Ret E.D.Bot
    end.

  Definition final := R.cfg_state (R.run_fuel 100 tf (R.initial_config [0])).
  Example successful : R.solve_fuel 100 tf [0] = Some final.
  Proof. vm_compute. reflexivity. Qed.

  Example decreasing_aggregate_reschedules_target :
    R.aggregate final 1 = E.D.Three /\
    E.M.lookup (R.sigma final) 1 = Some E.D.Three.
  Proof. vm_compute. split; reflexivity. Qed.
End DecreasingSide.
