From Stdlib Require Import List.
From TcSolvers Require Import common.Assumptions common.ConstraintSemantics.
Import ListNotations.
Set Implicit Arguments.

Module Type SEMANTICS (V : VAR) (D : DOMAIN) (CS : ConstraintSystems.S V D).
  Include ConstraintSemantics.Make V D CS.
End SEMANTICS.

(** The semantic part of comparison with an arbitrary partial post-solution.
    No finite domain, finite support, or source-strictness premise is used. *)
Module Make (V : VAR) (D : DOMAIN) (CS : ConstraintSystems.S V D)
  (Sem : SEMANTICS V D CS) (DL : DOMAIN_LAWS D).
  Import Sem.

  Lemma solution_le_refl : forall values, solution_le values values.
  Proof.
    intros values target value Hlookup. exists value.
    split; [exact Hlookup |apply DL.leq_refl].
  Qed.

  Lemma solution_le_trans : forall first second third,
    solution_le first second -> solution_le second third -> solution_le first third.
  Proof.
    intros first second third Hfirst Hsecond target value Hlookup.
    destruct (Hfirst target value Hlookup) as [middle [Hmiddle Hle]].
    destruct (Hsecond target middle Hmiddle) as [last [Hlast Hle']].
    exists last. split; [exact Hlast |eapply DL.leq_trans; eassumption].
  Qed.

  Lemma read_free_monotone body :
    (forall result, rhs_observes body result -> observed_reads result = []) ->
    rhs_dependencies_monotone body /\ rhs_effects_monotone body.
  Proof.
    intro Hempty. split.
    - intros lower higher Hlower Hhigher _. rewrite (Hempty lower Hlower).
      intros target Hin. contradiction.
    - intros lower higher Hlower Hhigher _.
      assert (Hvalid : forall result, rhs_observes body result ->
        observes_at (fun _ => D.bottom) body result).
      { intros result Hobs. split; [exact Hobs |].
        intros target value Hin.
        change (In (target, value) (observed_reads result)) in Hin.
        rewrite (Hempty result Hobs) in Hin. contradiction. }
      pose proof (observes_at_unique (Hvalid lower Hlower) (Hvalid higher Hhigher)) as Heq.
      subst higher. constructor.
      + apply DL.leq_refl.
      + intros target value Hin. exists value. split; [exact Hin |apply DL.leq_refl].
      + intros target Hin. exact Hin.
  Qed.

  (** Only reads whose targets are defined in the candidate are compared.
      Dependency monotonicity will establish definedness of all read targets. *)
  Definition common_reads_below (upper : partial_valuation)
    (reads : list (V.t * D.t)) : Prop :=
    forall target value candidate,
      In (target, value) reads -> upper target = Some candidate ->
      D.leq value candidate = true.

  (** Safe residual code. Continuations need only be safe for bounded reads;
      requiring every branch to stay in the candidate domain would be stronger
      than operational monotonicity and the paper's post-solution contract. *)
  Inductive bounded_rhs (upper : partial_valuation) (owner_value : D.t) :
    CS.rhs -> Prop :=
  | BoundedRet direct : D.leq direct owner_value = true ->
      bounded_rhs upper owner_value (CS.Ret direct)
  | BoundedGet target next candidate : upper target = Some candidate ->
      (forall value, D.leq value candidate = true ->
        bounded_rhs upper owner_value (next value)) ->
      bounded_rhs upper owner_value (CS.Get target next)
  | BoundedSide target raw next candidate : upper target = Some candidate ->
      D.leq raw candidate = true -> bounded_rhs upper owner_value next ->
      bounded_rhs upper owner_value (CS.Side target raw next)
  | BoundedSpawn target next : defined upper target ->
      bounded_rhs upper owner_value next ->
      bounded_rhs upper owner_value (CS.Spawn target next).

  Definition bounded_observations upper owner_value body : Prop :=
    forall result, rhs_observes body result ->
      common_reads_below upper (observed_reads result) ->
      observation_supported (defined upper) result /\
      observation_bounds upper owner_value result.

  Lemma bottom_reads_below upper body result :
    observes_at (fun _ => D.bottom) body result ->
    common_reads_below upper (observed_reads result).
  Proof.
    intros [_ Hreads] target value candidate Hin Hlookup.
    rewrite (Hreads target value Hin). apply DL.bottom_least.
  Qed.

  Theorem post_solution_bounds tf roots upper owner owner_value :
    post_solution tf roots upper -> upper owner = Some owner_value ->
    rhs_dependencies_monotone (tf owner) ->
    rhs_effects_monotone (tf owner) ->
    bounded_observations upper owner_value (tf owner).
  Proof.
    intros [_ Hpost] Howner Hdeps Heffects lower Hlower Hreads.
    destruct (Hpost owner owner_value Howner) as [higher [[Hhigher Hvalid] [Hd [He Hw]]]].
    assert (Hcommon : common_read_values_le lower higher).
    { intros target low high Hlow Hhigh.
      eapply Hreads; [exact Hlow |apply Hvalid; exact Hhigh]. }
    pose proof (Hdeps lower higher Hlower Hhigher Hcommon) as Hincluded.
    assert (Hvalues : valued_events_le (observed_reads lower) (observed_reads higher)).
    { intros target value Hin.
      assert (Ht : In target (map fst (observed_reads lower))).
      { apply in_map_iff. exists (target, value). now split. }
      apply Hincluded in Ht. apply in_map_iff in Ht.
      destruct Ht as [[other high] [Heq Hhigh]]. cbn in Heq; subst other.
      exists high. split; [exact Hhigh |eapply Hcommon; eassumption]. }
    pose proof (Heffects lower higher Hlower Hhigher Hvalues) as Hordered.
    assert (Hbounds : observation_bounds upper owner_value lower).
    { split.
      - eapply DL.leq_trans; [exact (Observation.direct_effect_le Hordered) |exact Hd].
      - split.
        + intros target value Hin.
          destruct (Observation.side_effects_le Hordered target value Hin)
            as [high [Hhigh Hle]].
          destruct (He target high Hhigh) as [candidate [Hcandidate Hbound]].
          exists candidate. split; [exact Hcandidate |eapply DL.leq_trans; eassumption].
        + intros target Hin. apply Hw.
          exact (Observation.spawn_effects_le Hordered target Hin). }
    split; [|exact Hbounds].
    split.
    - intros target value Hin.
      destruct (Hvalues target value Hin) as [high [Hhigh _]].
      exists high. apply Hvalid; exact Hhigh.
    - destruct Hbounds as [_ [Hsides Hspawns]]. split; [|exact Hspawns].
      intros target value Hin. destruct (Hsides target value Hin) as [candidate [Hcandidate _]].
      now exists candidate.
  Qed.

  Theorem bounded_observations_code upper owner_value body :
    bounded_observations upper owner_value body -> bounded_rhs upper owner_value body.
  Proof.
    induction body as [direct |target next IH |target raw next IH |target next IH]; intro Hall.
    - constructor.
      assert (Hr : common_reads_below upper []).
      { intros x v candidate Hin; contradiction. }
      exact (proj1 (proj2 (Hall _ (ObserveRet direct) Hr))).
    - destruct (observes_at_exists (fun _ => D.bottom) (next D.bottom)) as [result Hat].
      assert (Hobs : rhs_observes (CS.Get target next)
        {| Observation.observed_direct := observed_direct result;
           Observation.observed_reads := (target, D.bottom) :: observed_reads result;
           Observation.observed_sides := observed_sides result;
           Observation.observed_spawns := observed_spawns result |}).
      { constructor. exact (proj1 Hat). }
      assert (Hr : common_reads_below upper ((target, D.bottom) :: observed_reads result)).
      { intros x v candidate [Heq |Hin] Hlookup.
        - inversion Heq; subst. apply DL.bottom_least.
        - exact (@bottom_reads_below upper (next D.bottom) result Hat x v candidate Hin Hlookup). }
      destruct (proj1 (proj1 (Hall _ Hobs Hr)) target D.bottom (or_introl eq_refl))
        as [candidate Hcandidate].
      eapply BoundedGet; [exact Hcandidate |].
      intros value Hvalue. apply IH. intros tail Htail Hreads.
      assert (Hwhole : common_reads_below upper ((target, value) :: observed_reads tail)).
      { intros x v high [Heq |Hin] Hlookup.
        - inversion Heq; subst. rewrite Hcandidate in Hlookup; inversion Hlookup; subst; exact Hvalue.
        - eapply Hreads; eassumption. }
      destruct (Hall _ (@ObserveGet target value next tail Htail) Hwhole)
        as [[Hr' [He Hw]] Hbounds].
      split; [|exact Hbounds]. split; [|now split].
      intros x v Hin. apply Hr' with (value := v). right; exact Hin.
    - destruct (observes_at_exists (fun _ => D.bottom) next) as [result Hat].
      destruct (Hall _ (@ObserveSide target raw next result (proj1 Hat))
        (bottom_reads_below upper Hat)) as [_ [_ [Hsides _]]].
      destruct (Hsides target raw (or_introl eq_refl)) as [candidate [Hcandidate Hraw]].
      eapply BoundedSide; [exact Hcandidate |exact Hraw |].
      apply IH. intros tail Htail Hreads.
      destruct (Hall _ (@ObserveSide target raw next tail Htail) Hreads)
        as [[Hr [He Hw]] [Hd [Hs Hspawns]]].
      split.
      + split; [exact Hr |split; [|exact Hw]].
        intros x v Hin. apply He with (value := v); right; exact Hin.
      + split; [exact Hd |split; [|exact Hspawns]].
        intros x v Hin. apply Hs with (contribution := v); right; exact Hin.
    - destruct (observes_at_exists (fun _ => D.bottom) next) as [result Hat].
      destruct (Hall _ (@ObserveSpawn target next result (proj1 Hat))
        (bottom_reads_below upper Hat)) as [_ [_ [_ Hspawns]]].
      constructor; [apply Hspawns; left; reflexivity |].
      apply IH. intros tail Htail Hreads.
      destruct (Hall _ (@ObserveSpawn target next tail Htail) Hreads)
        as [[Hr [He Hw]] [Hd [Hs Hspawn]]].
      split.
      + split; [exact Hr |split; [exact He |]].
        intros x Hin. apply Hw; right; exact Hin.
      + split; [exact Hd |split; [exact Hs |]].
        intros x Hin. apply Hspawn; right; exact Hin.
  Qed.

  Corollary post_solution_code tf roots upper owner owner_value :
    post_solution tf roots upper -> upper owner = Some owner_value ->
    rhs_dependencies_monotone (tf owner) -> rhs_effects_monotone (tf owner) ->
    bounded_rhs upper owner_value (tf owner).
  Proof. intros. apply bounded_observations_code. eapply post_solution_bounds; eassumption. Qed.
End Make.
