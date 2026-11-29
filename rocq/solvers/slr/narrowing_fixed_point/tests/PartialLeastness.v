From Stdlib Require Import List.
From TcSolvers Require Import common.instances.Chain solvers.slr.narrowing_fixed_point.Theorems.
Import ListNotations.
Set Implicit Arguments.

Module E := Chain.
Module R := Theorems.Instances.Least.R.
Module N := Theorems.Instances.Least.N.
Module Sem := Theorems.Instances.Least.Sem.

(** The solved domain is {0,1,2,3}. Excluded owners have non-bottom direct
    results and non-bottom self side effects. The comparison candidate defines
    every natural number, with a strictly larger value for the read target. *)
Definition tf owner : R.ConstraintSystem.rhs :=
  match owner with
  | 0 => R.ConstraintSystem.Get 1 (fun value =>
      R.ConstraintSystem.Side 2 E.D.Bot
        (R.ConstraintSystem.Spawn 3 (R.ConstraintSystem.Ret value)))
  | 1 | 2 | 3 => R.ConstraintSystem.Ret E.D.Bot
  | _ => R.ConstraintSystem.Side owner E.D.Top (R.ConstraintSystem.Ret E.D.Top)
  end.
Definition final := R.cfg_state (N.run_fuel 150 tf (R.initial_config [0])).
Example successful : N.solve_fuel 150 tf [0] = Some final.
Proof. vm_compute. reflexivity. Qed.
Example actual_domain :
  E.M.lookup (R.sigma final) 0 = Some E.D.Bot /\
  E.M.lookup (R.sigma final) 1 = Some E.D.Bot /\
  E.M.lookup (R.sigma final) 2 = Some E.D.Bot /\
  E.M.lookup (R.sigma final) 3 = Some E.D.Bot /\
  E.M.lookup (R.sigma final) 4 = None.
Proof. vm_compute. repeat split; reflexivity. Qed.

Lemma root_observation result : Sem.rhs_observes (tf 0) result ->
  exists value, result =
    {| Sem.Observation.observed_direct := value;
       Sem.Observation.observed_reads := [(1,value)];
       Sem.Observation.observed_sides := [(2,E.D.Bot)];
       Sem.Observation.observed_spawns := [3] |}.
Proof.
  intro H; unfold tf in H; inversion H; subst.
  repeat match goal with Hobs : Sem.rhs_observes _ _ |- _ => inversion Hobs; subst; clear Hobs end.
  eexists; reflexivity.
Qed.
Lemma nonroot_read_free owner result : owner <> 0 -> Sem.rhs_observes (tf owner) result -> Sem.observed_reads result = [].
Proof.
  intros Howner Hobs; destruct owner as [|[|[|[|owner]]]]; [contradiction | | | |]; cbn [tf] in Hobs.
  all: repeat match goal with H : Sem.rhs_observes _ _ |- _ => inversion H; subst; clear H end; reflexivity.
Qed.
Lemma monotone : Theorems.Instances.Least.monotonic_system tf.
Proof.
  intro owner; destruct owner as [|owner].
  - split.
    + intros lower higher Hl Hh Hcommon.
      destruct (root_observation Hl) as [v ->]; destruct (root_observation Hh) as [w ->].
      intros x Hin; exact Hin.
    + intros lower higher Hl Hh Hreads.
      destruct (root_observation Hl) as [v ->]; destruct (root_observation Hh) as [w ->].
      destruct (Hreads 1 v (or_introl eq_refl)) as [w' [Hw Hle]].
      destruct Hw as [Heq |[]]; inversion Heq; subst w'.
      constructor; cbn; [exact Hle | |intros x Hin; exact Hin].
      intros target raw [Hside |[]]; inversion Hside; subst.
      exists E.D.Bot; split; [left; reflexivity |apply E.DL.leq_refl].
  - apply Theorems.Instances.Least.Core.Bounds.read_free_monotone; intros result Hobs.
    exact (@nonroot_read_free (S owner) result ltac:(discriminate) Hobs).
Qed.
Example least_successful_result : Theorems.Instances.Least.least_final_state tf [0] final.
Proof. exact (@Theorems.Instances.Least.successful_run_least 150 tf [0] final monotone successful). Qed.

Definition infinite_candidate : Sem.partial_valuation := fun owner =>
  Some (match owner with 0 | 1 => E.D.One | 2 | 3 => E.D.Bot | _ => E.D.Top end).
Example candidate_defines_every_unknown : forall owner, Sem.defined infinite_candidate owner.
Proof. intro owner; eexists; reflexivity. Qed.
Lemma candidate_post_solution : Sem.post_solution tf [0] infinite_candidate.
Proof.
  split; [intros root Hin; apply candidate_defines_every_unknown |].
  intros owner value Hlookup; destruct owner as [|[|[|[|owner]]]]; cbn [infinite_candidate] in Hlookup;
    inversion Hlookup; subst value.
  - exists {| Sem.Observation.observed_direct := E.D.One;
      Sem.Observation.observed_reads := [(1,E.D.One)];
      Sem.Observation.observed_sides := [(2,E.D.Bot)];
      Sem.Observation.observed_spawns := [3] |}.
    split.
    + split.
      * apply Sem.ObserveGet with (result :=
          {| Sem.Observation.observed_direct := E.D.One; Sem.Observation.observed_reads := [];
             Sem.Observation.observed_sides := [(2,E.D.Bot)]; Sem.Observation.observed_spawns := [3] |}).
        apply Sem.ObserveSide with (result :=
          {| Sem.Observation.observed_direct := E.D.One; Sem.Observation.observed_reads := [];
             Sem.Observation.observed_sides := []; Sem.Observation.observed_spawns := [3] |}).
        apply Sem.ObserveSpawn with (result :=
          {| Sem.Observation.observed_direct := E.D.One; Sem.Observation.observed_reads := [];
             Sem.Observation.observed_sides := []; Sem.Observation.observed_spawns := [] |}). constructor.
      * intros x v [Heq |[]]; inversion Heq; reflexivity.
    + split; [reflexivity |split].
      * intros x v [Heq |[]]; inversion Heq; subst; exists E.D.Bot; split; reflexivity.
      * intros x [<- |[]]; exists E.D.Bot; reflexivity.
  - exists {| Sem.Observation.observed_direct := E.D.Bot;
      Sem.Observation.observed_reads := []; Sem.Observation.observed_sides := [];
      Sem.Observation.observed_spawns := [] |}; split.
    + split; [constructor |intros x v Hin; contradiction].
    + split; [reflexivity |split; intros; contradiction].
  - exists {| Sem.Observation.observed_direct := E.D.Bot;
      Sem.Observation.observed_reads := []; Sem.Observation.observed_sides := [];
      Sem.Observation.observed_spawns := [] |}; split.
    + split; [constructor |intros x v Hin; contradiction].
    + split; [reflexivity |split; intros; contradiction].
  - exists {| Sem.Observation.observed_direct := E.D.Bot;
      Sem.Observation.observed_reads := []; Sem.Observation.observed_sides := [];
      Sem.Observation.observed_spawns := [] |}; split.
    + split; [constructor |intros x v Hin; contradiction].
    + split; [reflexivity |split; intros; contradiction].
  - exists {| Sem.Observation.observed_direct := E.D.Top;
      Sem.Observation.observed_reads := []; Sem.Observation.observed_sides := [(S (S (S (S owner))),E.D.Top)];
      Sem.Observation.observed_spawns := [] |}.
    split.
    + split; [|intros x v Hin; contradiction].
      apply Sem.ObserveSide with (result :=
        {| Sem.Observation.observed_direct := E.D.Top; Sem.Observation.observed_reads := [];
           Sem.Observation.observed_sides := []; Sem.Observation.observed_spawns := [] |}). constructor.
    +
    split; [reflexivity |split; [|intros x Hin; contradiction]].
    intros x v [Heq |[]]; inversion Heq; subst; exists E.D.Top; split; reflexivity.
Qed.
Example comparison_with_infinite_domain :
  Sem.solution_le (Theorems.Instances.Least.state_valuation final) infinite_candidate.
Proof. exact (@Theorems.Instances.Least.successful_run_below 150 tf [0] final infinite_candidate monotone candidate_post_solution successful). Qed.

Definition finite : Sem.finite_system tf [0].
Proof.
  refine (@Sem.Build_finite_system tf [0] [0;1;2;3;4] _ _ _).
  - repeat constructor; cbn; intuition discriminate.
  - intros owner [<- |[]]; cbn; intuition.
  - intros owner [<- |[<- |[<- |[<- |[<- |[]]]]]].
    + constructor; [cbn; intuition |intro value].
      constructor; [cbn; intuition |constructor; [cbn; intuition |constructor]].
    + constructor.
    + constructor.
    + constructor.
    + constructor; [cbn; intuition |constructor].
Defined.
Example source_strictness_is_false :
  ~ Theorems.Instances.Least.P.B.source_strict_on tf [0;1;2;3;4] [0].
Proof.
  intro Hstrict.
  set (result := {| Sem.Observation.observed_direct := E.D.Top;
    Sem.Observation.observed_reads := []; Sem.Observation.observed_sides := [(4,E.D.Top)];
    Sem.Observation.observed_spawns := [] |}).
  assert (Hobs : Sem.observes_at (fun _ => E.D.Bot) (tf 4) result).
  { split; [|intros target value Hin; contradiction].
    apply Sem.ObserveSide with (result :=
      {| Sem.Observation.observed_direct := E.D.Top; Sem.Observation.observed_reads := [];
         Sem.Observation.observed_sides := []; Sem.Observation.observed_spawns := [] |}). constructor. }
  destruct (Hstrict 4 ltac:(cbn; intuition) ltac:(cbn; intuition discriminate)
    (fun _ => E.D.Bot) result Hobs eq_refl) as [Hdirect _].
  discriminate Hdirect.
Qed.
Example total_least_without_source_strictness :
  exists fuel st, N.solve_fuel fuel tf [0] = Some st /\ Theorems.Instances.Least.least_final_state tf [0] st.
Proof.
  apply Theorems.Instances.Least.total_least_solution; [|exact monotone].
  apply Sem.finite_system_observation_support; exact finite.
Qed.

Print Assumptions Theorems.Instances.Least.successful_run_least.
Print Assumptions Theorems.Instances.Least.total_least_solution.
Print Assumptions comparison_with_infinite_domain.
