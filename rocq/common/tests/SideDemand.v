From Stdlib Require Import List.
From TcSolvers Require Import common.instances.Chain common.proofs.Bounds
  common.proofs.Semantics common.tests.ModelContracts.
Import ListNotations.
Set Implicit Arguments.

Module E := Chain.

Module Cases (T : TREES E.V E.D).
  Definition bottom owner : T.rhs :=
    match owner with
    | 0 => T.Side 1 E.D.Bot (T.Ret E.D.Bot)
    | _ => T.Ret E.D.One
    end.

  (** Reaching a bottom side target must evaluate its RHS, including further
      bottom side events. A self-target is already demanded and must not loop. *)
  Definition transitive owner : T.rhs :=
    match owner with
    | 0 => T.Side 0 E.D.Bot
        (T.Side 1 E.D.Bot (T.Ret E.D.Bot))
    | 1 => T.Side 2 E.D.Bot (T.Ret E.D.One)
    | _ => T.Ret E.D.Two
    end.

  (** A demanded bottom-valued owner still executes its non-bottom side effect. *)
  Definition effectful owner : T.rhs :=
    match owner with
    | 0 => T.Side 1 E.D.Bot (T.Ret E.D.Bot)
    | 1 => T.Side 2 E.D.Two (T.Ret E.D.Bot)
    | _ => T.Ret E.D.One
    end.
End Cases.

Module Make (T : TREES E.V E.D) (Sem : Semantics.SEMANTICS E.V E.D T)
    (State : STATE) (C : CORRECT E.V E.D E.M T Sem State).
  Module Store.
    Include ModelContracts.Correctness E.V E.D E.M T Sem State C.
  End Store.
  Module Bounds.
    Include Bounds.Make E.V E.D T Sem E.DL.
  End Bounds.
  Include Cases T.

  Lemma finite : Sem.finite_system bottom [0].
  Proof.
    refine (@Sem.Build_finite_system bottom [0] [0; 1] _ _ _).
    - constructor; [cbn; intuition discriminate |].
      constructor; [cbn; tauto |constructor].
    - intros x [<- |[]]. cbn; auto.
    - intros x [<- |[<- |[]]].
      + apply Sem.SupportedSide; [cbn; auto |constructor].
      + constructor.
  Qed.

  Example structural_support : Sem.structural_support bottom [0].
  Proof. apply Sem.finite_system_structural_support. exact finite. Qed.

  Example finite_discovery : C.Finite bottom [0].
  Proof. apply C.finite_of_structural_support. exact structural_support. Qed.

  Lemma read_free : forall owner result, Sem.rhs_observes (bottom owner) result ->
    Sem.observed_reads result = [].
  Proof.
    intros owner result Hobs. destruct owner; cbn [bottom] in Hobs;
      inversion Hobs; subst; cbn; auto.
    match goal with H : Sem.rhs_observes (T.Ret _) _ |- _ =>
      inversion H; reflexivity end.
  Qed.

  Example operationally_monotone : forall owner,
    Sem.rhs_dependencies_monotone (bottom owner) /\ Sem.rhs_effects_monotone (bottom owner).
  Proof. intro owner. apply Bounds.read_free_monotone. apply read_free. Qed.

  Definition result : Sem.observation :=
    {| Sem.observed_direct := E.D.Bot;
       Sem.observed_reads := [];
       Sem.observed_sides := [(1, E.D.Bot)];
       Sem.observed_spawns := [] |}.
  Lemma valid values : Sem.valid_observation values (bottom 0) result.
  Proof.
    split; [|intros x v Hin; contradiction].
    apply Sem.ObserveSide with (result :=
      {| Sem.observed_direct := E.D.Bot;
         Sem.observed_reads := [];
         Sem.observed_sides := [];
         Sem.observed_spawns := [] |}). constructor.
  Qed.
  Definition expected : Sem.partial_valuation := fun target =>
    match target with 0 => Some E.D.Bot | 1 => Some E.D.One | _ => None end.
  Example expected_is_a_partial_post_solution : Sem.post_solution bottom [0] expected.
  Proof.
    split; [intros root [<- |[]]; exists E.D.Bot; reflexivity |].
    intros owner value Hlookup. destruct owner as [|[|owner]]; cbn in Hlookup;
      try discriminate; inversion Hlookup; subst value.
    - exists result. split.
      + apply valid.
      + split; [reflexivity |split; [|intros x Hin; contradiction]].
        intros x v [Heq |[]]. inversion Heq; subst.
        exists E.D.One. split; reflexivity.
    - exists {| Sem.observed_direct := E.D.One;
        Sem.observed_reads := []; Sem.observed_sides := [];
        Sem.observed_spawns := [] |}.
      split; [split; [constructor |intros x v Hin; contradiction] |].
      split; [reflexivity |split; intros; contradiction].
  Qed.


  (** Separate the finite computations from the use of the public theorem.
      Every case checks definedness as well as the value at each target. *)
  Definition cases (test : T.system -> (Sem.partial_valuation -> Prop) -> Prop) :=
    test bottom (fun v => v 0 = Some E.D.Bot /\ v 1 = Some E.D.One) /\
    test transitive (fun v =>
      v 0 = Some E.D.Bot /\ v 1 = Some E.D.One /\ v 2 = Some E.D.Two) /\
    test effectful (fun v =>
      v 0 = Some E.D.Bot /\ v 1 = Some E.D.Bot /\ v 2 = Some E.D.Two).

  Definition computed fuel tf (matches : Sem.partial_valuation -> Prop) :=
    match C.R.solve_values_fuel fuel tf [0] with
    | Some values => matches (E.M.lookup values)
    | None => False
    end.

  Definition correct fuel tf (matches : Sem.partial_valuation -> Prop) :=
    exists values, C.R.solve_values_fuel fuel tf [0] = Some values /\
      matches (E.M.lookup values) /\ Sem.post_solution tf [0] (E.M.lookup values).

  Lemma check_case fuel tf matches : computed fuel tf matches -> correct fuel tf matches.
  Proof.
    unfold computed. destruct (C.R.solve_values_fuel fuel tf [0]) as [values|] eqn:H;
      [|contradiction].
    intro Hvalues. exists values. split; [exact H |].
    split; [exact Hvalues |exact (@Store.store_successful_correct fuel tf [0] values H)].
  Qed.

  Theorem check fuel : cases (computed fuel) -> cases (correct fuel).
  Proof.
    intros [single [chain effect]]. unfold cases.
    split; [apply check_case |split; apply check_case]; assumption.
  Qed.
End Make.
