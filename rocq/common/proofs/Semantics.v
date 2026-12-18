From Stdlib Require Import List.
From TcSolvers Require Export common.Specification.
Import ListNotations.
Set Implicit Arguments.
Module Make (V : VAR) (D : DOMAIN) (CS : Specification.TREES V D).
  Include Specification.Make V D CS.
  Definition valuation := V.t -> D.t.
  (** Internal total lookup, never a test for semantic definedness. *)
  Definition default_value (values : partial_valuation) (variable : V.t) : D.t :=
    match values variable with Some value => value | None => D.bottom end.

  Definition reads_at (values : valuation) (result : observation) : Prop :=
    forall target value,
      List.In (target, value) (observed_reads result) ->
      value = values target.

  Definition valuation_side_effects_below
    (values : valuation) (effects : list (V.t * D.t)) : Prop :=
    forall target value,
      List.In (target, value) effects ->
      D.leq value (values target) = true.

  Definition observes_at
    (values : valuation) (body : CS.rhs) (result : observation) : Prop :=
    rhs_observes body result /\ reads_at values result.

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
    intros target value Hin. unfold default_value, default_value.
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
      unfold reads_valid, reads_valid in *; congruence.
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

  (** Cut off transfers at the first operation outside the discovery witness.
      The replacement result is never used in a reachable execution. *)
  Fixpoint restrict_rhs (xs : list V.t) (body : CS.rhs) : CS.rhs :=
    match body with
    | CS.Ret d => CS.Ret d
    | CS.Get x k => if in_dec V.eq_dec x xs
        then CS.Get x (fun v => restrict_rhs xs (k v)) else CS.Ret D.bottom
    | CS.Side x d k => if in_dec V.eq_dec x xs
        then CS.Side x d (restrict_rhs xs k) else CS.Ret D.bottom
    | CS.Spawn x k => if in_dec V.eq_dec x xs
        then CS.Spawn x (restrict_rhs xs k) else CS.Ret D.bottom
    end.

  Definition restrict_system xs (tf : CS.system) : CS.system :=
    fun x => restrict_rhs xs (tf x).

  Definition restriction_finite xs tf roots
    (Hroots : forall x, In x roots -> In x xs) :
    finite_system (restrict_system xs tf) roots.
  Proof.
    refine {| support := nodup V.eq_dec xs; support_nodup := NoDup_nodup _ _ |}.
    - intros x Hx. apply nodup_In, Hroots, Hx.
    - intros owner _. unfold restrict_system.
      induction (tf owner) as [d |x k IH |x d k IH |x k IH]; cbn; try constructor.
      all: destruct (in_dec V.eq_dec x xs); constructor; auto; apply nodup_In; assumption.
  Defined.

  Theorem finite_system_structural_support : forall tf roots,
    finite_system tf roots -> structural_support tf roots.
  Proof.
    intros tf roots finite. exists (support finite).
    split; [apply support_nodup |split; [apply initial_supported |]].
    intros owner Howner. apply rhs_supported_observations.
    apply system_supported; exact Howner.
  Qed.

  Theorem structural_support_witness : forall tf roots,
    structural_support tf roots -> exists finite : finite_system tf roots, True.
  Proof.
    intros tf roots [variables [Hnodup [Hroots Hclosed]]].
    assert (Hcode : forall owner, In owner variables ->
      rhs_supported (fun target => In target variables) (tf owner)).
    { intros owner Howner. apply rhs_supported_observations. apply Hclosed; exact Howner. }
    exists {| support := variables; support_nodup := Hnodup;
      initial_supported := Hroots; system_supported := Hcode |}. exact I.
  Qed.

  (** Lightweight public aliases retain the identity of this instance's
      inductive types. Keep the proof extensions outside this view. *)
  Module Public.
    Definition partial_valuation := partial_valuation.
    Definition defined := defined.
    Definition solution_le := solution_le.
    Definition observation := observation.
    Definition Build_observation := Build_observation.
    Definition observed_direct := observed_direct.
    Definition observed_reads := observed_reads.
    Definition observed_sides := observed_sides.
    Definition observed_spawns := observed_spawns.
    Definition reads_valid := reads_valid.
    Definition observation_bounds := observation_bounds.
    Definition list_included {A : Type} := @list_included A.
    Definition valued_events_le := valued_events_le.
    Definition common_read_values_le := common_read_values_le.
    Definition effects_le := effects_le.
    Definition rhs_observes := rhs_observes.
    Definition valid_observation := valid_observation.
    Definition post_solution := post_solution.
    Definition least_solution := least_solution.
    Definition observation_supported := observation_supported.
    Definition rhs_dependencies_monotone := rhs_dependencies_monotone.
    Definition rhs_effects_monotone := rhs_effects_monotone.
    Definition monotonic_system := monotonic_system.
    Definition no_side_effects := no_side_effects.
    Definition structural_support := structural_support.
    Definition narrowing_fixed := narrowing_fixed.
  End Public.
End Make.

Module Type SEMANTICS (V : VAR) (D : DOMAIN) (CS : Specification.TREES V D).
  Include Make V D CS.
End SEMANTICS.
