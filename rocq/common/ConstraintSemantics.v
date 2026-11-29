From Stdlib Require Import List.
From TcSolvers Require Import
  common.ConstraintSystems
  common.Observations.

Import ListNotations.
Set Implicit Arguments.

(** Solver-independent semantics of transfer trees and finite constraint
    systems.  This module is proof-only and is not part of extraction. *)
Module Make
  (V : VAR)
  (D : DOMAIN)
  (CS : ConstraintSystems.S V D).

  Module Observation := Observations.Make V D.

  Definition valuation := Observation.valuation.
  Definition valuation_le_on := Observation.valuation_le_on.
  Definition observation := Observation.observation.
  Definition observed_direct := Observation.observed_direct.
  Definition observed_reads := Observation.observed_reads.
  Definition observed_sides := Observation.observed_sides.
  Definition observed_spawns := Observation.observed_spawns.
  Definition reads_at := Observation.reads_at.
  Definition partial_valuation := Observation.partial_valuation.
  Definition defined := Observation.defined.
  Definition default_value := Observation.default_value.
  Definition solution_le := Observation.solution_le.
  Definition reads_valid := Observation.reads_valid.
  Definition observation_bounds := Observation.observation_bounds.
  Definition list_included := @Observation.list_included.
  Definition valued_events_le := Observation.valued_events_le.
  Definition common_read_values_le := Observation.common_read_values_le.
  Definition effects_le := Observation.effects_le.
  Definition valuation_side_effects_below := Observation.side_effects_below.

  (** A structural observation records every read, side effect, and spawn of
      one path through a transfer tree. *)
  Inductive rhs_observes : CS.rhs -> observation -> Prop :=
  | ObserveRet :
      forall direct,
        rhs_observes (CS.Ret direct)
          {| Observation.observed_direct := direct;
             Observation.observed_reads := [];
             Observation.observed_sides := [];
             Observation.observed_spawns := [] |}
  | ObserveGet :
      forall target value next result,
        rhs_observes (next value) result ->
        rhs_observes (CS.Get target next)
          {| Observation.observed_direct := observed_direct result;
             Observation.observed_reads :=
               (target, value) :: observed_reads result;
             Observation.observed_sides := observed_sides result;
             Observation.observed_spawns := observed_spawns result |}
  | ObserveSide :
      forall target payload next result,
        rhs_observes next result ->
        rhs_observes (CS.Side target payload next)
          {| Observation.observed_direct := observed_direct result;
             Observation.observed_reads := observed_reads result;
             Observation.observed_sides :=
               (target, payload) :: observed_sides result;
             Observation.observed_spawns := observed_spawns result |}
  | ObserveSpawn :
      forall target next result,
        rhs_observes next result ->
        rhs_observes (CS.Spawn target next)
          {| Observation.observed_direct := observed_direct result;
             Observation.observed_reads := observed_reads result;
             Observation.observed_sides := observed_sides result;
             Observation.observed_spawns :=
               target :: observed_spawns result |}.

  Definition observes_at
    (values : valuation) (body : CS.rhs) (result : observation) : Prop :=
    rhs_observes body result /\ reads_at values result.

  (** Paper semantics. [None] is missing, whereas [Some D.bottom] is defined. *)
  Definition valid_observation
    (values : partial_valuation) (body : CS.rhs) (result : observation) : Prop :=
    rhs_observes body result /\ reads_valid values result.

  (** Only owners in the domain have obligations. The witness packages exact
      read agreement, numerical bounds, and side/spawn target materialization. *)
  Definition post_solution (tf : CS.system) (roots : list V.t)
    (values : partial_valuation) : Prop :=
    (forall root, In root roots -> defined values root) /\
    (forall owner owner_value, values owner = Some owner_value ->
      exists result, valid_observation values (tf owner) result /\
        observation_bounds values owner_value result).

  Definition least_solution (tf : CS.system) (roots : list V.t)
    (values : partial_valuation) : Prop :=
    post_solution tf roots values /\
    forall upper, post_solution tf roots upper -> solution_le values upper.

  (** Replay a transfer against a partial store.  [None] prevents a read from
      silently treating an unmaterialized variable as bottom. *)
  Inductive rhs_eval_with (lookup : V.t -> option D.t) :
    CS.rhs -> D.t -> list (V.t * D.t) -> list (V.t * D.t) -> Prop :=
  | EvalRet :
      forall direct,
        rhs_eval_with lookup (CS.Ret direct) direct [] []
  | EvalGet :
      forall target value next direct reads effects,
        lookup target = Some value ->
        rhs_eval_with lookup (next value) direct reads effects ->
        rhs_eval_with lookup (CS.Get target next)
          direct ((target, value) :: reads) effects
  | EvalSide :
      forall target value next direct reads effects,
        rhs_eval_with lookup next direct reads effects ->
        rhs_eval_with lookup (CS.Side target value next)
          direct reads ((target, value) :: effects)
  | EvalSpawn :
      forall target next direct reads effects,
        rhs_eval_with lookup next direct reads effects ->
        rhs_eval_with lookup (CS.Spawn target next) direct reads effects.

  Lemma rhs_eval_reads_lookup : forall lookup body direct reads effects,
    rhs_eval_with lookup body direct reads effects ->
    forall target value, List.In (target, value) reads -> lookup target = Some value.
  Proof.
    intros lookup body direct reads effects Heval. induction Heval;
      intros observed value' Hin; cbn in Hin.
    - contradiction.
    - destruct Hin as [Heq | Hin];
        [inversion Heq; subst; exact H |now apply IHHeval].
    - now apply IHHeval.
    - now apply IHHeval.
  Qed.

  Theorem valid_observation_unique : forall values body left right,
    valid_observation values body left ->
    valid_observation values body right -> left = right.
  Proof.
    intros values body left right [Hleft Hl] [Hright Hr].
    revert right Hright Hr.
    induction Hleft; intros other Hother Hreads; inversion Hother; subst.
    - reflexivity.
    - assert (Heq : value = value0).
      { pose proof (Hl target value (or_introl eq_refl)).
        pose proof (Hreads target value0 (or_introl eq_refl)). congruence. }
      subst value0. assert (Heq : result = result0).
      { apply IHHleft; auto; intros x v Hin;
          [apply Hl |apply Hreads]; right; exact Hin. }
      now rewrite Heq.
    - assert (Heq : result = result0) by (apply IHHleft; auto).
      now rewrite Heq.
    - assert (Heq : result = result0) by (apply IHHleft; auto).
      now rewrite Heq.
  Qed.

  Theorem valid_observation_replay : forall values body result,
    valid_observation values body result ->
    rhs_eval_with values body (observed_direct result)
      (observed_reads result) (observed_sides result).
  Proof.
    intros values body result [Hobs Hreads].
    induction Hobs; cbn.
    - constructor.
    - econstructor; [apply Hreads; left; reflexivity |].
      apply IHHobs. intros x v Hin. apply Hreads. right; exact Hin.
    - constructor. apply IHHobs; exact Hreads.
    - constructor. apply IHHobs; exact Hreads.
  Qed.

  Theorem replay_valid_observation : forall values body direct reads sides,
    rhs_eval_with values body direct reads sides ->
    exists result, valid_observation values body result /\
      observed_direct result = direct /\ observed_reads result = reads /\
      observed_sides result = sides.
  Proof.
    intros values body direct reads sides Hrun.
    induction Hrun as [direct
      |target value next direct reads sides Hlookup Htail
        [result [[Hobs Hreads] [Hd [Hr He]]]]
      |target value next direct reads sides Htail
        [result [[Hobs Hreads] [Hd [Hr He]]]]
      |target next direct reads sides Htail
        [result [[Hobs Hreads] [Hd [Hr He]]]]].
    - eexists; split; [split; [constructor |intros x v Hin; contradiction]
        |repeat split; reflexivity].
    - eexists; split; [split; [econstructor; exact Hobs |]
        |cbn; repeat split; congruence].
      intros x v [Heq |Hin]; [inversion Heq; subst; exact Hlookup
        |apply Hreads; exact Hin].
    - eexists; split; [split; [econstructor; exact Hobs |exact Hreads]
        |cbn; repeat split; congruence].
    - eexists; split; [split; [econstructor; exact Hobs |exact Hreads]
        |cbn; repeat split; congruence].
  Qed.

  Lemma valid_observation_default : forall values body result,
    valid_observation values body result ->
    observes_at (default_value values) body result.
  Proof.
    intros values body result [Hobs Hreads]. split; [exact Hobs |].
    intros target value Hin. unfold default_value, Observation.default_value.
    rewrite (Hreads target value Hin). reflexivity.
  Qed.

  Theorem replay_unique : forall values body direct reads sides direct' reads' sides',
    rhs_eval_with values body direct reads sides ->
    rhs_eval_with values body direct' reads' sides' ->
    direct = direct' /\ reads = reads' /\ sides = sides'.
  Proof.
    intros values body direct reads sides direct' reads' sides' Hleft Hright.
    destruct (replay_valid_observation Hleft) as [left [Hl [Hd [Hr He]]]].
    destruct (replay_valid_observation Hright) as [right [Hright' [Hd' [Hr' He']]]].
    pose proof (valid_observation_unique Hl Hright') as Heq. subst right.
    repeat split; congruence.
  Qed.

  Lemma valid_observation_total_lookup : forall values body result,
    valid_observation (fun target => Some (values target)) body result <->
    observes_at values body result.
  Proof.
    intros values body result; split; intros [Hobs Hreads]; split; auto;
      intros target value Hin; specialize (Hreads target value Hin);
      unfold reads_valid, Observation.reads_valid in *; congruence.
  Qed.

  Theorem observes_at_unique : forall values body left right,
    observes_at values body left -> observes_at values body right -> left = right.
  Proof.
    intros values body left right Hleft Hright.
    apply valid_observation_unique with (values := fun x => Some (values x))
      (body := body); apply valid_observation_total_lookup; assumption.
  Qed.

  Lemma observes_at_exists : forall values body,
    exists result, observes_at values body result.
  Proof.
    intros values body. induction body as
      [direct |target next IH |target payload next IH |target next IH].
    - eexists; split; [constructor |intros x v Hin; contradiction].
    - destruct (IH (values target)) as [result [Hobs Hreads]].
      eexists; split; [econstructor; exact Hobs |].
      intros x v [Heq |Hin]; [inversion Heq; reflexivity |apply Hreads; exact Hin].
    - destruct IH as [result [Hobs Hreads]].
      eexists; split; [econstructor; exact Hobs |exact Hreads].
    - destruct IH as [result [Hobs Hreads]].
      eexists; split; [econstructor; exact Hobs |exact Hreads].
  Qed.

  (** Universal bounds are a consequence of the existential contract, rather
      than a replacement for the required valid witness. *)
  Theorem post_solution_observation : forall tf roots values owner owner_value,
    post_solution tf roots values -> values owner = Some owner_value ->
    forall result, valid_observation values (tf owner) result ->
      observation_bounds values owner_value result.
  Proof.
    intros tf roots values owner owner_value [_ Hpost] Howner result Hvalid.
    destruct (Hpost owner owner_value Howner) as [witness [Hwitness Hbounds]].
    rewrite <- (valid_observation_unique Hwitness Hvalid). exact Hbounds.
  Qed.

  Inductive rhs_supported
    (supported : V.t -> Prop) : CS.rhs -> Prop :=
  | SupportedRet :
      forall value,
        rhs_supported supported (CS.Ret value)
  | SupportedGet :
      forall target next,
        supported target ->
        (forall value, rhs_supported supported (next value)) ->
        rhs_supported supported (CS.Get target next)
  | SupportedSide :
      forall target value next,
        supported target ->
        rhs_supported supported next ->
        rhs_supported supported (CS.Side target value next)
  | SupportedSpawn :
      forall target next,
        supported target ->
        rhs_supported supported next ->
        rhs_supported supported (CS.Spawn target next).

  Definition observation_supported (supported : V.t -> Prop)
    (result : observation) : Prop :=
    (forall target value, In (target, value) (observed_reads result) -> supported target) /\
    (forall target value, In (target, value) (observed_sides result) -> supported target) /\
    (forall target, In target (observed_spawns result) -> supported target).

  Theorem rhs_supported_observations : forall supported body,
    rhs_supported supported body <->
    forall result, rhs_observes body result -> observation_supported supported result.
  Proof.
    intros supported body; split.
    - intros Hsupported result Hobs. revert Hsupported.
      induction Hobs; intro Hsupported; inversion Hsupported; subst.
      + repeat split; intros; contradiction.
      + destruct (IHHobs (H2 value)) as [Hr [He Hw]].
        split; [|now split]; intros x v [Heq |Hin];
          [inversion Heq; subst; assumption |apply Hr with (value := v); exact Hin].
      + destruct (IHHobs H3) as [Hr [He Hw]].
        split; [exact Hr |split; [|exact Hw]].
        intros x v [Heq |Hin]; [inversion Heq; subst; assumption
          |apply He with (value := v); exact Hin].
      + destruct (IHHobs H2) as [Hr [He Hw]].
        split; [exact Hr |split; [exact He |]].
        intros x [Heq |Hin]; [subst; assumption |apply Hw; exact Hin].
    - induction body as
        [direct |target next IH |target payload next IH |target next IH]; intro Hall.
      + constructor.
      + constructor.
        * destruct (observes_at_exists (fun _ => D.bottom) (next D.bottom))
            as [result [Hobs _]].
          exact (proj1 (Hall _ (@ObserveGet target D.bottom next result Hobs))
            target D.bottom (or_introl eq_refl)).
        * intro value; apply IH. intros result Hobs.
          destruct (Hall _ (@ObserveGet target value next result Hobs)) as [Hr [He Hw]].
          split; [|now split]. intros x v Hin. apply Hr with (value := v); right; exact Hin.
      + constructor.
        * destruct (observes_at_exists (fun _ => D.bottom) next) as [result [Hobs _]].
          exact (proj1 (proj2 (Hall _ (@ObserveSide target payload next result Hobs)))
            target payload (or_introl eq_refl)).
        * apply IH. intros result Hobs.
          destruct (Hall _ (@ObserveSide target payload next result Hobs)) as [Hr [He Hw]].
          split; [exact Hr |split; [|exact Hw]].
          intros x v Hin. apply He with (value := v); right; exact Hin.
      + constructor.
        * destruct (observes_at_exists (fun _ => D.bottom) next) as [result [Hobs _]].
          exact (proj2 (proj2 (Hall _ (@ObserveSpawn target next result Hobs)))
            target (or_introl eq_refl)).
        * apply IH. intros result Hobs.
          destruct (Hall _ (@ObserveSpawn target next result Hobs)) as [Hr [He Hw]].
          split; [exact Hr |split; [exact He |]].
          intros x Hin. apply Hw; right; exact Hin.
  Qed.

  Definition rhs_dependencies_monotone (body : CS.rhs) : Prop :=
    forall lower upper,
      rhs_observes body lower ->
      rhs_observes body upper ->
      common_read_values_le lower upper ->
      list_included
        (List.map fst (observed_reads lower))
        (List.map fst (observed_reads upper)).

  Definition rhs_effects_monotone (body : CS.rhs) : Prop :=
    forall lower upper,
      rhs_observes body lower ->
      rhs_observes body upper ->
      valued_events_le
        (observed_reads lower) (observed_reads upper) ->
      effects_le lower upper.

  Record system_monotone_on
    (tf : CS.system) (variables : list V.t) : Prop := {
    system_dependencies_monotone :
      forall owner,
        List.In owner variables ->
        rhs_dependencies_monotone (tf owner);
    system_effects_monotone :
      forall owner,
        List.In owner variables ->
        rhs_effects_monotone (tf owner);
  }.

  (** Legacy total-valuation contracts on a fixed support. These support
      internal proofs and explicit legacy interfaces; [post_solution] and
      [least_solution] above are the paper's partial-valuation contracts. *)
  Definition post_solution_on
    (tf : CS.system) (variables : list V.t) (values : valuation) : Prop :=
    forall owner,
      List.In owner variables ->
      forall result,
        observes_at values (tf owner) result ->
        D.leq (observed_direct result) (values owner) = true /\
        valuation_side_effects_below values (observed_sides result) /\
        list_included (observed_spawns result) variables.

  (** The covered unknowns include every spawn encountered at this valuation. *)
  Definition spawn_closed_on
    (tf : CS.system) (variables : list V.t) (values : valuation) : Prop :=
    forall owner, List.In owner variables ->
      forall result, observes_at values (tf owner) result ->
        list_included (observed_spawns result) variables.

  Lemma post_solution_on_intro : forall tf variables values,
    spawn_closed_on tf variables values ->
    (forall owner, List.In owner variables ->
      forall result, observes_at values (tf owner) result ->
        D.leq (observed_direct result) (values owner) = true /\
        valuation_side_effects_below values (observed_sides result)) ->
    post_solution_on tf variables values.
  Proof.
    intros tf variables values Hclosed Hvalues owner Hin result Hobs.
    destruct (Hvalues owner Hin result Hobs) as [Hdirect Hsides].
    split; [exact Hdirect |]. split; [exact Hsides |].
    exact (Hclosed owner Hin result Hobs).
  Qed.

  Definition least_solution_on
    (tf : CS.system) (variables : list V.t) (values : valuation) : Prop :=
    post_solution_on tf variables values /\
    forall upper,
      post_solution_on tf variables upper ->
      valuation_le_on variables values upper.

  Record finite_system (tf : CS.system) (initial : list V.t) : Type := {
    support : list V.t;
    support_nodup : NoDup support;
    initial_supported :
      forall x, List.In x initial -> List.In x support;
    system_supported :
      forall x,
        List.In x support ->
        rhs_supported (fun y => List.In y support) (tf x);
  }.

  (** Paper finite support: every structural observation, including every
      possible read value, stays in one finite set containing the roots. *)
  Definition finite_support (tf : CS.system) (roots : list V.t) : Prop :=
    exists variables : list V.t,
      NoDup variables /\
      (forall root, In root roots -> In root variables) /\
      (forall owner, In owner variables ->
        forall result, rhs_observes (tf owner) result ->
          observation_supported (fun target => In target variables) result).

  Theorem finite_system_observation_support : forall tf roots,
    finite_system tf roots -> finite_support tf roots.
  Proof.
    intros tf roots finite. exists (support finite).
    split; [apply support_nodup |split; [apply initial_supported |]].
    intros owner Howner. apply rhs_supported_observations.
    apply system_supported; exact Howner.
  Qed.

  Theorem finite_support_constructor_witness : forall tf roots,
    finite_support tf roots -> exists finite : finite_system tf roots, True.
  Proof.
    intros tf roots [variables [Hnodup [Hroots Hclosed]]].
    assert (Hcode : forall owner, In owner variables ->
      rhs_supported (fun target => In target variables) (tf owner)).
    { intros owner Howner. apply rhs_supported_observations. apply Hclosed; exact Howner. }
    exists {| support := variables; support_nodup := Hnodup;
      initial_supported := Hroots; system_supported := Hcode |}. exact I.
  Qed.

  Record closed_finite_system
    (tf : CS.system) (variables : list V.t) : Prop := {
    closed_variables_nodup : NoDup variables;
    closed_system_supported :
      forall owner,
        List.In owner variables ->
        rhs_supported
          (fun target => List.In target variables) (tf owner);
  }.

End Make.

(** A semantic instance can be shared by state specifications and comparison
    proofs without generating a second observation or replay relation. *)
Module Type SEMANTICS (V : VAR) (D : DOMAIN) (CS : ConstraintSystems.S V D).
  Include Make V D CS.
End SEMANTICS.
