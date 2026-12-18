From Stdlib Require Import List.
From TcSolvers Require Import common.instances.Chain common.proofs.Bounds
  common.proofs.Semantics common.tests.ModelContracts.
Import ListNotations.
Set Implicit Arguments.

Module E := Chain.

Module Make (T : TREES E.V E.D) (Sem : Semantics.SEMANTICS E.V E.D T)
    (State : STATE) (C : LEAST E.V E.D E.M T Sem State).
  Module Store.
    Include ModelContracts.Leastness E.V E.D E.M T Sem State C.
  End Store.
  Module Bounds.
    Include Bounds.Make E.V E.D T Sem E.DL.
  End Bounds.

  (** The solved domain is {0,1,2,3}. Excluded owners have non-bottom direct
      results and non-bottom self side effects. The comparison candidate defines
      every natural number, with a strictly larger value for the read target. *)
  Definition tf owner : T.rhs :=
    match owner with
    | 0 => T.Get 1 (fun value =>
        T.Side 2 E.D.Bot
          (T.Spawn 3 (T.Ret value)))
    | 1 | 2 | 3 => T.Ret E.D.Bot
    | _ => T.Side owner E.D.Top (T.Ret E.D.Top)
    end.

  Lemma root_observation result : Sem.rhs_observes (tf 0) result ->
    exists value, result =
      {| Sem.observed_direct := value;
         Sem.observed_reads := [(1,value)];
         Sem.observed_sides := [(2,E.D.Bot)];
         Sem.observed_spawns := [3] |}.
  Proof.
    intro H; unfold tf in H; inversion H; subst.
    repeat match goal with Hobs : Sem.rhs_observes _ _ |- _ => inversion Hobs; subst; clear Hobs end.
    eexists; reflexivity.
  Qed.

  Lemma nonroot_read_free owner result : owner <> 0 ->
    Sem.rhs_observes (tf owner) result -> Sem.observed_reads result = [].
  Proof.
    intros Howner Hobs; destruct owner as [|[|[|[|owner]]]]; [contradiction | | | |]; cbn [tf] in Hobs.
    all: repeat match goal with H : Sem.rhs_observes _ _ |- _ => inversion H; subst; clear H end; reflexivity.
  Qed.

  Lemma monotone : Sem.monotonic_system tf.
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
    - apply Bounds.read_free_monotone; intros result Hobs.
      exact (@nonroot_read_free (S owner) result ltac:(discriminate) Hobs).
  Qed.

  Definition infinite_candidate : Sem.partial_valuation := fun owner =>
    Some (match owner with 0 | 1 => E.D.One | 2 | 3 => E.D.Bot | _ => E.D.Top end).
  Example candidate_defines_every_unknown : forall owner, Sem.defined infinite_candidate owner.
  Proof. intro owner; eexists; reflexivity. Qed.

  Lemma candidate_post_solution : Sem.post_solution tf [0] infinite_candidate.
  Proof.
    split; [intros root Hin; apply candidate_defines_every_unknown |].
    intros owner value Hlookup; destruct owner as [|[|[|[|owner]]]]; cbn [infinite_candidate] in Hlookup;
      inversion Hlookup; subst value.
    2-4: (exists {| Sem.observed_direct := E.D.Bot;
        Sem.observed_reads := []; Sem.observed_sides := []; Sem.observed_spawns := [] |};
      split; [split; [constructor |intros x v Hin; contradiction] |
        split; [reflexivity |split; intros; contradiction]]).
    - exists {| Sem.observed_direct := E.D.One;
        Sem.observed_reads := [(1,E.D.One)];
        Sem.observed_sides := [(2,E.D.Bot)];
        Sem.observed_spawns := [3] |}.
      split.
      + split.
        * apply Sem.ObserveGet with (result :=
            {| Sem.observed_direct := E.D.One; Sem.observed_reads := [];
               Sem.observed_sides := [(2,E.D.Bot)]; Sem.observed_spawns := [3] |}).
          apply Sem.ObserveSide with (result :=
            {| Sem.observed_direct := E.D.One; Sem.observed_reads := [];
               Sem.observed_sides := []; Sem.observed_spawns := [3] |}).
          apply Sem.ObserveSpawn with (result :=
            {| Sem.observed_direct := E.D.One; Sem.observed_reads := [];
               Sem.observed_sides := []; Sem.observed_spawns := [] |}). constructor.
        * intros x v [Heq |[]]; inversion Heq; reflexivity.
      + split; [reflexivity |split].
        * intros x v [Heq |[]]; inversion Heq; subst; exists E.D.Bot; split; reflexivity.
        * intros x [<- |[]]; exists E.D.Bot; reflexivity.
    - exists {| Sem.observed_direct := E.D.Top;
        Sem.observed_reads := []; Sem.observed_sides := [(S (S (S (S owner))),E.D.Top)];
        Sem.observed_spawns := [] |}.
      split.
      + split; [|intros x v Hin; contradiction].
        apply Sem.ObserveSide with (result :=
          {| Sem.observed_direct := E.D.Top; Sem.observed_reads := [];
             Sem.observed_sides := []; Sem.observed_spawns := [] |}). constructor.
      + split; [reflexivity |split; [|intros x Hin; contradiction]].
        intros x v [Heq |[]]; inversion Heq; subst; exists E.D.Top; split; reflexivity.
  Qed.

  (** The support also contains 4. The actual run must leave it undefined. *)
  Lemma structural_support : Sem.structural_support tf [0].
  Proof.
    apply Sem.finite_system_structural_support.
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
  Qed.

  Definition expected (values : Sem.partial_valuation) :=
    values 0 = Some E.D.Bot /\ values 1 = Some E.D.Bot /\
    values 2 = Some E.D.Bot /\ values 3 = Some E.D.Bot /\ values 4 = None.

  Definition computed fuel :=
    match C.R.solve_values_fuel fuel tf [0] with
    | Some values => expected (E.M.lookup values)
    | None => False
    end.

  Definition comparison_with_infinite_domain fuel :=
    exists values, C.R.solve_values_fuel fuel tf [0] = Some values /\
      expected (E.M.lookup values) /\
      Sem.least_solution tf [0] (E.M.lookup values) /\
      Sem.solution_le (E.M.lookup values) infinite_candidate.

  Theorem check fuel : computed fuel -> comparison_with_infinite_domain fuel.
  Proof.
    unfold computed. destruct (C.R.solve_values_fuel fuel tf [0]) as [values|] eqn:H;
      [|contradiction].
    intro Hvalues. exists values. split; [exact H |]. split; [exact Hvalues |].
    pose proof (@Store.store_successful_least fuel tf [0] values monotone H) as Hleast.
    split; [exact Hleast |exact (proj2 Hleast _ candidate_post_solution)].
  Qed.

  Example total_least :
    exists fuel values, C.R.solve_values_fuel fuel tf [0] = Some values /\
      Sem.least_solution tf [0] (E.M.lookup values).
  Proof.
    apply Store.store_total_least; [|exact monotone].
    apply C.finite_of_structural_support. exact structural_support.
  Qed.
End Make.
