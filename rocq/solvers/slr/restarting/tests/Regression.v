From Stdlib Require Import List.
From TcSolvers Require Import common.tests.SideDemand solvers.slr.restarting.tests.Clients.
Import ListNotations.

Module R := Clients.JoinCorrect.R.
Module T := R.ConstraintSystem.

(** A back read controls owner 0. Its two effects on owner 2 accumulate,
    and the spawned owner 3 must be included in the final post-solution. *)
Definition effects_and_spawn owner : T.rhs :=
  match owner with
  | 0 => T.Get 1 (fun value =>
      T.Side 2 E.D.One (T.Side 2 E.D.Two
        (T.Spawn 3 (T.Ret value))))
  | 1 => T.Get 0 (fun _ => T.Ret E.D.Three)
  | 2 => T.Ret E.D.Bot
  | _ => T.Get 2 (fun value => T.Ret value)
  end.
Definition example_final := R.cfg_state
  (R.run_fuel 128 effects_and_spawn (R.initial_config [0])).
Example effects_and_spawn_terminates : R.solve_fuel 128 effects_and_spawn [0] = Some example_final.
Proof. vm_compute; reflexivity. Qed.
Example effects_and_spawn_values :
  R.sigma_value example_final 0 = E.D.Three /\
  R.sigma_value example_final 2 = E.D.Two /\
  R.sigma_value example_final 3 = E.D.Two /\
  R.stored_contribution example_final 0 2 = E.D.Two.
Proof. vm_compute; repeat split; reflexivity. Qed.
Example effects_and_spawn_correct :
  Clients.JoinCorrect.Sem.post_solution effects_and_spawn [0]
    (fun x => E.M.lookup (R.sigma example_final) x).
Proof.
  exact (@Clients.JoinCorrect.successful_run_correct 128 effects_and_spawn [0]
    example_final effects_and_spawn_terminates).
Qed.

(** Writing from a higher owner changes the incoming effect without
    promoting owner 0 to a controlled owner. *)
Definition two_owners := R.materialize
  (R.materialize (R.observe (R.observe R.empty_state 0) 1) 0) 1.
Definition writer := R.fresh_frame two_owners 1 tt.
Definition incoming_write := R.write_side_contribution two_owners writer 0 E.D.One.
Example incoming_write_changes : snd incoming_write = true.
Proof. vm_compute; reflexivity. Qed.
Example incoming_write_preserves_uncontrolled_owner :
  R.controlled (fst incoming_write) = R.controlled two_owners.
Proof. vm_compute; reflexivity. Qed.

(** Exercise all combinations of phase reset and dead-side elimination
    with controlled-owner recomputation disabled. *)
Module ReaderWakeupsOnly.
  Module BaseFeatures.
    Definition restart_side_phases := false.
    Definition eliminate_dead_sides := false.
    Definition recompute_controlled := false.
  End BaseFeatures.
  Module ResetFeatures.
    Definition restart_side_phases := true.
    Definition eliminate_dead_sides := false.
    Definition recompute_controlled := false.
  End ResetFeatures.
  Module DeadFeatures.
    Definition restart_side_phases := false.
    Definition eliminate_dead_sides := true.
    Definition recompute_controlled := false.
  End DeadFeatures.
  Module BothFeatures := Restarting.ReaderWakeupsOnlyFeatures.
  Module Case (Features : Restarting.FEATURES).
    Module R := Restarting.Make E.V E.D U E.S E.M Rk Features.
    Module System. Include SideDemand.Cases R.ConstraintSystem. End System.
    Definition demands_side_target :=
      exists st, R.solve_fuel 100 System.bottom [0] = Some st /\
        E.M.lookup (R.sigma st) 1 = Some E.D.One.
  End Case.
  Module Base := Case BaseFeatures.
  Module Reset := Case ResetFeatures.
  Module Dead := Case DeadFeatures.
  Module Both := Case BothFeatures.
  Example all_settings_demand_side_targets :
    Base.demands_side_target /\ Reset.demands_side_target /\
    Dead.demands_side_target /\ Both.demands_side_target.
  Proof. repeat split; eexists; vm_compute; split; reflexivity. Qed.
End ReaderWakeupsOnly.
