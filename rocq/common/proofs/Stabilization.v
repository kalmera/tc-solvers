From Stdlib Require Import List Lia Wellfounded Wf_nat Relations.
From TcSolvers Require Import common.Specification.
Import ListNotations.
Set Implicit Arguments.

(** A numerical measure is one sufficient proof technique for concrete updates. *)
Lemma stabilizes_by_measure {P A : Type} (measure : P -> A -> nat)
    (equiv : A -> A -> Prop) (update : P -> A -> A -> P * A) :
  (forall p d d', equiv d d' -> measure p d = measure p d') ->
  (forall p d i, measure (fst (update p d i)) (snd (update p d i)) <= measure p d) ->
  (forall p d i, ~ equiv (snd (update p d i)) d ->
    measure (fst (update p d i)) (snd (update p d i)) < measure p d) ->
  (forall a b, equiv a b \/ ~ equiv a b) ->
  (forall d, equiv d d) ->
  (forall a b c, equiv a b -> equiv b c -> equiv a c) ->
  stabilizes equiv update.
Proof.
  intros Hext Hweak Hstrict Hdec Hrefl Htrans.
  refine (wf_incl _ _ _ _ (well_founded_ltof _ (fun s : P * A => measure (fst s) (snd s)))).
  intros last first [Hpath Hneq]. unfold ltof.
  assert (Hbound : measure (fst last) (snd last) <= measure (fst first) (snd first) /\
    (measure (fst last) (snd last) = measure (fst first) (snd first) ->
      equiv (snd last) (snd first))).
  { clear Hneq. induction Hpath as [s |[p d] i t last Hstep _ [Hle Heq]].
    - auto.
    - pose proof (Hweak p d i) as Hw. pose proof (Hstrict p d i) as Hs.
      unfold update_step in Hstep. cbn in Hstep.
      destruct (update p d i) as [q e].
      destruct Hstep as [-> |[He ->]]; cbn in *.
      + split; [lia |]. intro H. eapply Htrans; [apply Heq; lia |].
        destruct (Hdec e d) as [He |Hne]; [exact He |]. specialize (Hs Hne); lia.
      + rewrite (Hext _ _ _ He) in Hw. split; [lia |]. intro. apply Heq. lia. }
  destruct Hbound as [Hle Heq]. assert (Hne : measure (fst last) (snd last) <> measure (fst first) (snd first)) by auto. lia.
Qed.

(** Finite products of independent update sequences. A weak step can change
    phases. Only a change of value justifies another round of induction. *)
Module Product (V : VAR) (D : DOMAIN) (U : UPDATE V D)
  (DL : DOMAIN_LAWS D) (UL : UPDATE_LAWS V D U).
  Definition cell := ((bool * V.t) * (U.phase * D.t))%type.
  Definition t := list cell.
  Definition single (b : bool) (x : V.t) (p : U.phase) (d : D.t) : t :=
    [((b, x), (p, d))].
  Definition follows (a b : cell) :=
    fst a = fst b /\
    updates UL.equivalent (U.update (fst (fst b)) (snd (fst b))) (snd b) (snd a).
  Definition equal_value (a b : cell) := UL.equivalent (snd (snd a)) (snd (snd b)).
  Definition weak := Forall2 follows.
  Definition same := Forall2 equal_value.
  Definition change (a b : t) := weak a b /\ ~ same a b.
  (** The witness records a change even if later steps restore the value. *)
  Definition strict (a b : t) := exists m, weak a m /\ change m b.

  Lemma follows_refl a : follows a a.
  Proof. split; [reflexivity |constructor]. Qed.
  Lemma follows_trans a b c : follows a b -> follows b c -> follows a c.
  Proof.
    intros [E H] [F K]. split; [congruence |].
    rewrite F in H. generalize (snd a) H. clear H.
    induction K; intros; [assumption |econstructor 2; eauto].
  Qed.
  Lemma value_trans a b c : equal_value a b -> equal_value b c -> equal_value a c.
  Proof. intros [H1 H2] [H3 H4]. split; eapply DL.leq_trans; eauto. Qed.
  Lemma value_sym a b : equal_value a b -> equal_value b a.
  Proof. intros [? ?]; split; assumption. Qed.
  Lemma value_dec a b : equal_value a b \/ ~ equal_value a b.
  Proof.
    unfold equal_value, UL.equivalent.
    destruct (D.leq _ _), (D.leq (snd (snd b)) (snd (snd a))); intuition discriminate.
  Qed.
  Lemma weak_refl a : weak a a.
  Proof. unfold weak; induction a; constructor; auto using follows_refl. Qed.
  Lemma weak_trans a b c : weak a b -> weak b c -> weak a c.
  Proof.
    unfold weak in *; intro H. revert c. induction H; intros c K; inversion K; subst; constructor;
      eauto using follows_trans.
  Qed.
  Lemma same_sym a b : same a b -> same b a.
  Proof. unfold same. intro H. induction H; constructor; auto using value_sym. Qed.
  Lemma same_trans a b c : same a b -> same b c -> same a c.
  Proof.
    unfold same in *; intro H. revert c. induction H; intros c K; inversion K; subst; constructor;
      eauto using value_trans.
  Qed.
  Lemma same_dec a b : same a b \/ ~ same a b.
  Proof.
    revert b. induction a as [|x xs IH]; intros [|y ys]; try solve [right; intro H; inversion H].
    - left; constructor.
    - destruct (value_dec x y), (IH ys); [left; constructor; assumption |..];
        right; intro Hs; inversion Hs; contradiction.
  Qed.
  Lemma change_strict a b : change a b -> strict a b.
  Proof. intro H; exists a; auto using weak_refl. Qed.
  Lemma weak_strict a b c : weak a b -> strict b c -> strict a c.
  Proof. intros H [m [K E]]. exists m; split; eauto using weak_trans. Qed.
  Lemma strict_weak a b c : strict a b -> weak b c -> strict a c.
  Proof.
    intros [m [H [K N]]] L. destruct (same_dec b c) as [E |E].
    - exists m. split; [exact H |]. split; [eauto using weak_trans |].
      intro F. apply N. eapply same_trans; [exact F |now apply same_sym].
    - exists b. split; [eauto using weak_trans |now split].
  Qed.
  Lemma cell_wf : well_founded (fun a b => follows a b /\ ~ equal_value a b).
  Proof.
    intros [[kind x] s]. induction s as [s IH] using (well_founded_induction (UL.update_stabilizes kind x)).
    constructor. intros [[k y] u] [[H E] N]. cbn in H. inversion H; subst.
    apply IH; now split.
  Qed.

  Lemma same_refl a : same a a.
  Proof. unfold same; induction a; constructor; auto. split; apply DL.leq_refl. Qed.
  Lemma weak_acc a b : weak a b -> Acc change b -> Acc change a.
  Proof.
    intros W H. destruct (same_dec a b) as [E |N].
    - constructor. intros z [T K]. eapply Acc_inv; [exact H |].
      split; [eauto using weak_trans |]. intro F. apply K.
      eapply same_trans; [exact F |now apply same_sym].
    - exact (Acc_inv H (conj W N)).
  Qed.

  (** During a sequence of equivalent updates either component may advance
      its phase. Keep its original state as the induction bound until the
      first change in that component. *)
  Lemma cons_acc h xs : Acc change xs -> Acc change (h :: xs).
  Proof.
    revert xs. induction h as [h IHh] using (well_founded_induction cell_wf).
    intros xs Hxs.
    enough (forall k, follows k h -> equal_value k h -> Acc change (k :: xs)) as Hall.
    { apply Hall; [apply follows_refl |split; apply DL.leq_refl]. }
    induction Hxs as [xs Hacc IHxs].
    enough (forall k ys, follows k h -> equal_value k h -> weak ys xs ->
        same ys xs -> Acc change (k :: ys)) as Hall.
    { intros; apply Hall; auto using same_refl, weak_refl. }
    intros k ys Hk Ek Hy Ey. constructor. intros zs [H N].
    inversion H as [|j ? us ? Hj Hu]; subst.
    assert (J : follows j h) by (eapply follows_trans; eauto).
    assert (T : weak us xs) by (eapply weak_trans; eauto).
    destruct (value_dec j h) as [Ej |Nj].
    - destruct (same_dec us xs) as [Eu |Nu].
      + exfalso. apply N. constructor; [eapply value_trans; [exact Ej |now apply value_sym]
        |eapply same_trans; [exact Eu |now apply same_sym]].
      + apply IHxs; [now split |assumption |assumption].
    - apply IHh; [now split |]. eapply weak_acc; [exact T |now constructor].
  Qed.
  Lemma strict_wf : well_founded strict.
  Proof.
    assert (H : well_founded change).
    { intro xs. induction xs; [constructor; intros y [H N]; inversion H; subst; exfalso; apply N; constructor |].
      now apply cons_acc. }
    intro xs. induction xs as [xs IH] using (well_founded_induction H).
    constructor. intros ys [m [Hy Hm]].
    specialize (IH m Hm). constructor. intros zs Hz.
    eapply Acc_inv; [exact IH |eapply strict_weak; eauto].
  Qed.

  Lemma app_weak a b c d : weak a b -> weak c d -> weak (a ++ c) (b ++ d).
  Proof. apply Forall2_app. Qed.
  Lemma app_same a b c d : weak a b -> same (a ++ c) (b ++ d) -> same a b /\ same c d.
  Proof.
    unfold weak, same. intro H. induction H; cbn.
    - auto using Forall2_nil.
    - intro E. inversion E; subst. specialize (IHForall2 ltac:(assumption)).
      destruct IHForall2. split; [constructor |]; assumption.
  Qed.
  Lemma app_change_l a b c d : change a b -> weak c d -> change (a ++ c) (b ++ d).
  Proof.
    intros [W N] T. split; [now apply app_weak |].
    intro E; apply N. apply (proj1 (@app_same a b c d W E)).
  Qed.
  Lemma app_change_r a b c d : weak a b -> change c d -> change (a ++ c) (b ++ d).
  Proof.
    intros W [T N]. split; [now apply app_weak |].
    intro E; apply N. apply (proj2 (@app_same a b c d W E)).
  Qed.

  Fixpoint collect (xs : list V.t) (f : V.t -> t) : t :=
    match xs with [] => [] | x :: rest => f x ++ collect rest f end.
  Lemma collect_weak xs f g :
    (forall x, In x xs -> weak (f x) (g x)) -> weak (collect xs f) (collect xs g).
  Proof.
    induction xs; cbn; intros H; [apply weak_refl |].
    apply app_weak; auto.
  Qed.
  Lemma collect_change xs f g x : In x xs ->
    (forall y, In y xs -> weak (f y) (g y)) -> change (f x) (g x) ->
    change (collect xs f) (collect xs g).
  Proof.
    induction xs; cbn; [contradiction |]. intros [-> |Hin] H K.
    - apply app_change_l; auto. apply collect_weak; auto.
    - apply app_change_r; auto.
  Qed.
  Lemma update_weak b x p d i :
    weak (single b x (fst (U.update b x p d i)) (snd (U.update b x p d i)))
      (single b x p d).
  Proof.
    constructor; [|constructor]. split; [reflexivity |].
    eapply updates_cons with (input := i) (t := U.update b x p d i); [now left |].
    cbn. rewrite <- surjective_pairing. constructor.
  Qed.
  Lemma keep_weak b x p d i q e : U.update b x p d i = (q,e) -> UL.equivalent e d ->
    weak (single b x q d) (single b x p d).
  Proof.
    intros E H. constructor; [|constructor]. split; [reflexivity |]. cbn.
    eapply updates_cons with (input := i) (t := (q,d)); [|constructor].
    unfold update_step; cbn. rewrite E. right; auto.
  Qed.
  Lemma update_change b x p d i : ~ UL.equivalent (snd (U.update b x p d i)) d ->
    change (single b x (fst (U.update b x p d i)) (snd (U.update b x p d i)))
      (single b x p d).
  Proof. intro N. split; [apply update_weak |intro H; inversion H; apply N; assumption]. Qed.
End Product.
