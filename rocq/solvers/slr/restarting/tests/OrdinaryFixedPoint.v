From Stdlib Require Import List.
From TcSolvers Require Import solvers.slr.restarting.tests.Clients.
Import ListNotations.

Module Enabled := Clients.Correct.R.

(** Owner 0 reads only 1. The back edge from 1 controls 0, whose update
    nevertheless depends on its own stored value. Slow narrowing needs
    several ordinary updates to reach One. *)
Definition enabled_tf owner : Enabled.ConstraintSystem.rhs :=
  if E.V.eq_dec owner 0 then
    Enabled.ConstraintSystem.Get 1 (fun _ => Enabled.ConstraintSystem.Ret E.D.One)
  else Enabled.ConstraintSystem.Get 0 (fun _ => Enabled.ConstraintSystem.Ret E.D.Bot).
Example controlled_recomputation_reaches_fixedness :
  exists final,
    Enabled.solve_fuel 200 enabled_tf [0] = Some final /\
    Enabled.sigma_value final 0 = E.D.One /\
    E.WN.narrow (Enabled.sigma_value final 0) E.D.One =
      Enabled.sigma_value final 0.
Proof. eexists. vm_compute. repeat split; reflexivity. Qed.

(** Check the public fixedness guarantee on a pure cycle. *)
Module Ordinary.
  Module R := Clients.Ordinary.R.
  Module Sem := Clients.Ordinary.Sem.
  Module T := R.ConstraintSystem.
  Definition controlled_constant owner : T.rhs :=
    match owner with
    | 0 => T.Get 1 (fun _ => T.Ret E.D.One)
    | 1 => T.Get 0 (fun _ => T.Ret E.D.One)
    | _ => T.Ret E.D.Bot
    end.

  Lemma constant_read_monotone target value :
    Sem.rhs_dependencies_monotone (T.Get target (fun _ => T.Ret value)) /\
    Sem.rhs_effects_monotone (T.Get target (fun _ => T.Ret value)).
  Proof.
    split; intros lower upper Hlower Hupper Hvalues; inversion Hlower; subst; inversion Hupper; subst.
    all: repeat match goal with H : _ (T.Ret _) _ |- _ => inversion H; subst; clear H end.
    - cbn; intros x Hin; exact Hin.
    - constructor; [apply E.DL.leq_refl |intros x payload Hin; contradiction |intros x Hin; contradiction].
  Qed.
  Lemma controlled_constant_monotone : Sem.monotonic_system controlled_constant.
  Proof.
    intros owner; destruct owner as [|[|owner]]; cbn [controlled_constant]; try apply constant_read_monotone.
    split; intros lower upper Hlower Hupper Hvalues; inversion Hlower; subst; inversion Hupper; subst.
    - intros x Hin; contradiction.
    - constructor; [apply E.DL.leq_refl |intros x payload Hin; contradiction |intros x Hin; contradiction].
  Qed.
  Lemma controlled_constant_pure : Sem.no_side_effects controlled_constant.
  Proof.
    intros owner result Hobs. destruct owner as [|[|owner]]; cbn [controlled_constant] in Hobs;
      inversion Hobs; subst; try reflexivity.
    all: match goal with H : _ (T.Ret _) _ |- _ =>
      inversion H; reflexivity end.
  Qed.
  Definition constant_final := R.cfg_state (R.run_fuel 128 controlled_constant (R.initial_config [0])).

  Example recomputation_terminates :
    R.solve_fuel 128 controlled_constant [0] = Some constant_final.
  Proof. vm_compute; reflexivity. Qed.
  Example recomputation_fixed_value :
    R.sigma_value constant_final 0 = E.D.One.
  Proof. vm_compute; reflexivity. Qed.

  Example result_narrowing_fixed :
    Sem.narrowing_fixed E.WN.narrow
      controlled_constant (fun x => E.M.lookup (R.sigma constant_final) x).
  Proof.
    eapply Clients.Ordinary.successful_run_fixed; [reflexivity |apply controlled_constant_monotone |
      apply controlled_constant_pure |exact recomputation_terminates].
  Qed.
End Ordinary.

Print Assumptions Clients.Ordinary.ordinary_avoids_fallback.
Print Assumptions Clients.Ordinary.total_fixed.
