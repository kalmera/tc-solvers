From Stdlib Require Import List Arith.PeanoNat.
From TcSolvers Require Import common.PartialBounds common.instances.Chain
  solvers.slr.simple.Theorems solvers.slr.restarting.Theorems
  solvers.slr.narrowing_fixed_point.Theorems.
Import ListNotations.
Set Implicit Arguments.

(** Checked side-target demands after the solver-side execution repairs. These use join updates with constructive finite height,
    finite support, first-discovery ranks, and operational monotonicity.
    Even a bottom side contribution requires its target to be solved. *)

Module Simple.
  Module E := Chain.
  Module R := TcSolvers.solvers.slr.simple.Theorems.Instances.Least.R.
  Module Sem := TcSolvers.solvers.slr.simple.Theorems.Instances.Least.Sem.
  Module Run := TcSolvers.solvers.slr.simple.Theorems.Instances.Least.R.
  Module Bounds.
    Include PartialBounds.Make E.V E.D R.ConstraintSystem Sem E.DL.
  End Bounds.
  Definition tf owner : R.ConstraintSystem.rhs :=
    match owner with
    | 0 => R.ConstraintSystem.Side 1 E.D.Bot (R.ConstraintSystem.Ret E.D.Bot)
    | _ => R.ConstraintSystem.Ret E.D.One
    end.
  Definition final := R.cfg_state (Run.run_fuel 100 tf (R.initial_config [0])).
  Definition values : Sem.partial_valuation := fun target => E.M.lookup (R.sigma final) target.

  Example successful : Run.solve_fuel 100 tf [0] = Some final.
  Proof. vm_compute. reflexivity. Qed.
  Example root_defined_bottom : values 0 = Some E.D.Bot.
  Proof. vm_compute. reflexivity. Qed.
  Example side_target_evaluated : values 1 = Some E.D.One.
  Proof. vm_compute. reflexivity. Qed.

  Lemma finite : Sem.finite_system tf [0].
  Proof.
    refine (@Sem.Build_finite_system tf [0] [0; 1] _ _ _).
    - constructor; [cbn; intuition discriminate |].
      constructor; [cbn; tauto |constructor].
    - intros x [<- |[]]. cbn; auto.
    - intros x [<- |[<- |[]]].
      + apply Sem.SupportedSide; [cbn; auto |constructor].
      + constructor.
  Qed.
  Example observation_finite_support : Sem.finite_support tf [0].
  Proof. apply Sem.finite_system_observation_support. exact finite. Qed.

  Lemma read_free : forall owner result, Sem.rhs_observes (tf owner) result ->
    Sem.observed_reads result = [].
  Proof.
    intros owner result Hobs. destruct owner; cbn [tf] in Hobs;
      inversion Hobs; subst; cbn; auto.
    match goal with H : Sem.rhs_observes (R.ConstraintSystem.Ret _) _ |- _ =>
      inversion H; reflexivity end.
  Qed.
  Example operationally_monotone : forall owner,
    Sem.rhs_dependencies_monotone (tf owner) /\ Sem.rhs_effects_monotone (tf owner).
  Proof. intro owner. apply Bounds.read_free_monotone. apply read_free. Qed.

  Definition result : Sem.observation :=
    {| Sem.Observation.observed_direct := E.D.Bot;
       Sem.Observation.observed_reads := [];
       Sem.Observation.observed_sides := [(1, E.D.Bot)];
       Sem.Observation.observed_spawns := [] |}.
  Lemma valid : Sem.valid_observation values (tf 0) result.
  Proof.
    split; [|intros x v Hin; contradiction].
    apply Sem.ObserveSide with (result :=
      {| Sem.Observation.observed_direct := E.D.Bot;
         Sem.Observation.observed_reads := [];
         Sem.Observation.observed_sides := [];
         Sem.Observation.observed_spawns := [] |}). constructor.
  Qed.
  Definition expected : Sem.partial_valuation := fun target =>
    match target with 0 => Some E.D.Bot | 1 => Some E.D.One | _ => None end.
  Example expected_is_a_partial_post_solution : Sem.post_solution tf [0] expected.
  Proof.
    split; [intros root [<- |[]]; exists E.D.Bot; reflexivity |].
    intros owner value Hlookup. destruct owner as [|[|owner]]; cbn in Hlookup;
      try discriminate; inversion Hlookup; subst value.
    - exists result. split.
      + split; [exact (proj1 valid) |intros x v Hin; contradiction].
      + split; [reflexivity |split; [|intros x Hin; contradiction]].
        intros x v [Heq |[]]. inversion Heq; subst.
        exists E.D.One. split; reflexivity.
    - exists {| Sem.Observation.observed_direct := E.D.One;
        Sem.Observation.observed_reads := []; Sem.Observation.observed_sides := [];
        Sem.Observation.observed_spawns := [] |}.
      split; [split; [constructor |intros x v Hin; contradiction] |].
      split; [reflexivity |split; intros; contradiction].
  Qed.
  Example successful_result_is_partial_post_solution : Sem.post_solution tf [0] values.
  Proof.
    exact (@TcSolvers.solvers.slr.simple.Theorems.Instances.Least.Internal.Total.solve_fuel_partial_correct
      100 tf [0] final successful).
  Qed.
End Simple.

Module Restarting.
  Module E := Chain.
  Module R := TcSolvers.solvers.slr.restarting.Theorems.Instances.Least.R.
  Module Sem := TcSolvers.solvers.slr.restarting.Theorems.Instances.Least.Sem.
  Module Run := TcSolvers.solvers.slr.restarting.Theorems.Instances.Least.R.
  Module Bounds.
    Include PartialBounds.Make E.V E.D R.ConstraintSystem Sem E.DL.
  End Bounds.
  Definition tf owner : R.ConstraintSystem.rhs :=
    match owner with
    | 0 => R.ConstraintSystem.Side 1 E.D.Bot (R.ConstraintSystem.Ret E.D.Bot)
    | _ => R.ConstraintSystem.Ret E.D.One
    end.
  Definition final := R.cfg_state (Run.run_fuel 100 tf (R.initial_config [0])).
  Definition values : Sem.partial_valuation := fun target => E.M.lookup (R.sigma final) target.

  Example successful : Run.solve_fuel 100 tf [0] = Some final.
  Proof. vm_compute. reflexivity. Qed.
  Example root_defined_bottom : values 0 = Some E.D.Bot.
  Proof. vm_compute. reflexivity. Qed.
  Example side_target_evaluated : values 1 = Some E.D.One.
  Proof. vm_compute. reflexivity. Qed.

  Lemma finite : Sem.finite_system tf [0].
  Proof.
    refine (@Sem.Build_finite_system tf [0] [0; 1] _ _ _).
    - constructor; [cbn; intuition discriminate |].
      constructor; [cbn; tauto |constructor].
    - intros x [<- |[]]. cbn; auto.
    - intros x [<- |[<- |[]]].
      + apply Sem.SupportedSide; [cbn; auto |constructor].
      + constructor.
  Qed.
  Example observation_finite_support : Sem.finite_support tf [0].
  Proof. apply Sem.finite_system_observation_support. exact finite. Qed.

  Lemma read_free : forall owner result, Sem.rhs_observes (tf owner) result ->
    Sem.observed_reads result = [].
  Proof.
    intros owner result Hobs. destruct owner; cbn [tf] in Hobs;
      inversion Hobs; subst; cbn; auto.
    match goal with H : Sem.rhs_observes (R.ConstraintSystem.Ret _) _ |- _ =>
      inversion H; reflexivity end.
  Qed.
  Example operationally_monotone : forall owner,
    Sem.rhs_dependencies_monotone (tf owner) /\ Sem.rhs_effects_monotone (tf owner).
  Proof. intro owner. apply Bounds.read_free_monotone. apply read_free. Qed.

  Definition result : Sem.observation :=
    {| Sem.Observation.observed_direct := E.D.Bot;
       Sem.Observation.observed_reads := [];
       Sem.Observation.observed_sides := [(1, E.D.Bot)];
       Sem.Observation.observed_spawns := [] |}.
  Lemma valid : Sem.valid_observation values (tf 0) result.
  Proof.
    split; [|intros x v Hin; contradiction].
    apply Sem.ObserveSide with (result :=
      {| Sem.Observation.observed_direct := E.D.Bot;
         Sem.Observation.observed_reads := [];
         Sem.Observation.observed_sides := [];
         Sem.Observation.observed_spawns := [] |}). constructor.
  Qed.
  Definition expected : Sem.partial_valuation := fun target =>
    match target with 0 => Some E.D.Bot | 1 => Some E.D.One | _ => None end.
  Example expected_is_a_partial_post_solution : Sem.post_solution tf [0] expected.
  Proof.
    split; [intros root [<- |[]]; exists E.D.Bot; reflexivity |].
    intros owner value Hlookup. destruct owner as [|[|owner]]; cbn in Hlookup;
      try discriminate; inversion Hlookup; subst value.
    - exists result. split.
      + split; [exact (proj1 valid) |intros x v Hin; contradiction].
      + split; [reflexivity |split; [|intros x Hin; contradiction]].
        intros x v [Heq |[]]. inversion Heq; subst.
        exists E.D.One. split; reflexivity.
    - exists {| Sem.Observation.observed_direct := E.D.One;
        Sem.Observation.observed_reads := []; Sem.Observation.observed_sides := [];
        Sem.Observation.observed_spawns := [] |}.
      split; [split; [constructor |intros x v Hin; contradiction] |].
      split; [reflexivity |split; intros; contradiction].
  Qed.
  Example successful_result_is_partial_post_solution : Sem.post_solution tf [0] values.
  Proof.
    exact (@TcSolvers.solvers.slr.restarting.Theorems.Instances.Least.Internal.successful_run_partial_correct
      100 tf [0] final successful).
  Qed.
End Restarting.

Module Narrowing.
  Module E := Chain.
  Module R := TcSolvers.solvers.slr.narrowing_fixed_point.Theorems.Instances.Least.R.
  Module Sem := TcSolvers.solvers.slr.narrowing_fixed_point.Theorems.Instances.Least.Sem.
  Module Run := TcSolvers.solvers.slr.narrowing_fixed_point.Theorems.Instances.Least.N.
  Module Bounds.
    Include PartialBounds.Make E.V E.D R.ConstraintSystem Sem E.DL.
  End Bounds.
  Definition tf owner : R.ConstraintSystem.rhs :=
    match owner with
    | 0 => R.ConstraintSystem.Side 1 E.D.Bot (R.ConstraintSystem.Ret E.D.Bot)
    | _ => R.ConstraintSystem.Ret E.D.One
    end.
  Definition final := R.cfg_state (Run.run_fuel 100 tf (R.initial_config [0])).
  Definition values : Sem.partial_valuation := fun target => E.M.lookup (R.sigma final) target.

  Example successful : Run.solve_fuel 100 tf [0] = Some final.
  Proof. vm_compute. reflexivity. Qed.
  Example root_defined_bottom : values 0 = Some E.D.Bot.
  Proof. vm_compute. reflexivity. Qed.
  Example side_target_evaluated : values 1 = Some E.D.One.
  Proof. vm_compute. reflexivity. Qed.

  Lemma finite : Sem.finite_system tf [0].
  Proof.
    refine (@Sem.Build_finite_system tf [0] [0; 1] _ _ _).
    - constructor; [cbn; intuition discriminate |].
      constructor; [cbn; tauto |constructor].
    - intros x [<- |[]]. cbn; auto.
    - intros x [<- |[<- |[]]].
      + apply Sem.SupportedSide; [cbn; auto |constructor].
      + constructor.
  Qed.
  Example observation_finite_support : Sem.finite_support tf [0].
  Proof. apply Sem.finite_system_observation_support. exact finite. Qed.

  Lemma read_free : forall owner result, Sem.rhs_observes (tf owner) result ->
    Sem.observed_reads result = [].
  Proof.
    intros owner result Hobs. destruct owner; cbn [tf] in Hobs;
      inversion Hobs; subst; cbn; auto.
    match goal with H : Sem.rhs_observes (R.ConstraintSystem.Ret _) _ |- _ =>
      inversion H; reflexivity end.
  Qed.
  Example operationally_monotone : forall owner,
    Sem.rhs_dependencies_monotone (tf owner) /\ Sem.rhs_effects_monotone (tf owner).
  Proof. intro owner. apply Bounds.read_free_monotone. apply read_free. Qed.

  Definition result : Sem.observation :=
    {| Sem.Observation.observed_direct := E.D.Bot;
       Sem.Observation.observed_reads := [];
       Sem.Observation.observed_sides := [(1, E.D.Bot)];
       Sem.Observation.observed_spawns := [] |}.
  Lemma valid : Sem.valid_observation values (tf 0) result.
  Proof.
    split; [|intros x v Hin; contradiction].
    apply Sem.ObserveSide with (result :=
      {| Sem.Observation.observed_direct := E.D.Bot;
         Sem.Observation.observed_reads := [];
         Sem.Observation.observed_sides := [];
         Sem.Observation.observed_spawns := [] |}). constructor.
  Qed.
  Definition expected : Sem.partial_valuation := fun target =>
    match target with 0 => Some E.D.Bot | 1 => Some E.D.One | _ => None end.
  Example expected_is_a_partial_post_solution : Sem.post_solution tf [0] expected.
  Proof.
    split; [intros root [<- |[]]; exists E.D.Bot; reflexivity |].
    intros owner value Hlookup. destruct owner as [|[|owner]]; cbn in Hlookup;
      try discriminate; inversion Hlookup; subst value.
    - exists result. split.
      + split; [exact (proj1 valid) |intros x v Hin; contradiction].
      + split; [reflexivity |split; [|intros x Hin; contradiction]].
        intros x v [Heq |[]]. inversion Heq; subst.
        exists E.D.One. split; reflexivity.
    - exists {| Sem.Observation.observed_direct := E.D.One;
        Sem.Observation.observed_reads := []; Sem.Observation.observed_sides := [];
        Sem.Observation.observed_spawns := [] |}.
      split; [split; [constructor |intros x v Hin; contradiction] |].
      split; [reflexivity |split; intros; contradiction].
  Qed.
  Example successful_result_is_partial_post_solution : Sem.post_solution tf [0] values.
  Proof.
    exact (@TcSolvers.solvers.slr.narrowing_fixed_point.Theorems.Instances.Least.Internal.successful_run_partial_correct
      100 tf [0] final successful).
  Qed.
End Narrowing.

(** The four paper Restarting registrations disable controlled-owner
    recomputation. Check the repaired demand behavior in each of those settings too. *)
Module PaperRestarting.
  Module Raw := TcSolvers.solvers.slr.restarting.Restarting.
  Module E := Chain.
  Module U := JoinUpdate E.V E.D.
  Module Ranks := ListDiscoveryOrder E.V.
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
  Module BothFeatures := Raw.ReaderWakeupsOnlyFeatures.
  Module Case (Features : Raw.FEATURES).
    Module R := Raw.Make E.V E.D U E.S E.M Ranks Features.
    Definition tf owner : R.ConstraintSystem.rhs :=
      match owner with
      | 0 => R.ConstraintSystem.Side 1 E.D.Bot (R.ConstraintSystem.Ret E.D.Bot)
      | _ => R.ConstraintSystem.Ret E.D.One
      end.
    Definition final := R.cfg_state (R.run_fuel 100 tf (R.initial_config [0])).
    Definition demands_side_target := R.solve_fuel 100 tf [0] = Some final /\
      E.M.lookup (R.sigma final) 1 = Some E.D.One.
  End Case.
  Module Base := Case BaseFeatures.
  Module Reset := Case ResetFeatures.
  Module Dead := Case DeadFeatures.
  Module Both := Case BothFeatures.
  Example all_four_paper_settings_demand_side_targets :
    Base.demands_side_target /\ Reset.demands_side_target /\ Dead.demands_side_target /\ Both.demands_side_target.
  Proof. vm_compute. repeat split; reflexivity. Qed.
End PaperRestarting.

Print Assumptions Simple.successful_result_is_partial_post_solution.
Print Assumptions Restarting.successful_result_is_partial_post_solution.
Print Assumptions Narrowing.successful_result_is_partial_post_solution.
