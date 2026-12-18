From Stdlib Require Import List Bool Arith.PeanoNat Lia.
From TcSolvers Require Import common.JoinUpdate common.instances.Chain
  common.proofs.Semantics.
Import ListNotations.
Set Implicit Arguments.

(** From bottom the first proper input can pick any natural number.
    Subsequent strict improvements count down, so every choice stabilizes
    but no natural number at bottom can bound all choices. *)
Module D <: DOMAIN.
  Definition t := option nat.
  Definition bottom : t := None.
  Definition leq (a b : t) :=
    match a,b with None,_ => true | Some _,None => false
    | Some x,Some y => Nat.leb y x end.
  Definition join (a b : t) :=
    match a,b with None,_ => b | _,None => a
    | Some x,Some y => Some (Nat.min x y) end.
End D.
Module DL <: DOMAIN_LAWS D.
  Ltac order := cbn; intros; try discriminate; try reflexivity;
    repeat rewrite Nat.leb_le in *; lia.
  Lemma leq_refl x : D.leq x x = true.
  Proof. destruct x; order. Qed.
  Lemma leq_trans x y z : D.leq x y = true -> D.leq y z = true -> D.leq x z = true.
  Proof. destruct x,y,z; order. Qed.
  Lemma bottom_least x : D.leq D.bottom x = true.
  Proof. reflexivity. Qed.
  Lemma join_upper_left x y : D.leq x (D.join x y) = true.
  Proof. destruct x,y; order. Qed.
  Lemma join_upper_right x y : D.leq y (D.join x y) = true.
  Proof. destruct x,y; order. Qed.
  Lemma join_least x y z : D.leq x z = true -> D.leq y z = true ->
    D.leq (D.join x y) z = true.
  Proof. destruct x,y,z; order. Qed.
  Lemma join_commutative x y :
    D.leq (D.join x y) (D.join y x) = true /\ D.leq (D.join y x) (D.join x y) = true.
  Proof. destruct x,y; split; order. Qed.
  Lemma join_associative x y z :
    D.leq (D.join (D.join x y) z) (D.join x (D.join y z)) = true /\
    D.leq (D.join x (D.join y z)) (D.join (D.join x y) z) = true.
  Proof. destruct x,y,z; split; order. Qed.
End DL.
Module E := Chain.
Module U := JoinUpdate E.V D.
Module UL <: UPDATE_LAWS E.V D U.
  Include JoinUpdateCoreLaws E.V D DL.
  Lemma update_stabilizes : forall b x, stabilizes equivalent (U.update b x).
  Proof.
    apply join_stabilizes.
    assert (H : forall n, Acc ascent (Some n)).
    { intro n. induction n using (well_founded_induction Nat.lt_wf_0).
      constructor. intros [m|] [L N]; [|discriminate].
      apply H. apply Nat.leb_le in L.
      destruct (Nat.eq_dec m n) as [-> |]; [|lia].
      exfalso; apply N. split; apply DL.leq_refl. }
    intros [n|]; [apply H |]. constructor. intros [n|] [_ N]; [apply H |].
    exfalso; apply N. split; reflexivity.
  Qed.
End UL.

Example no_update_credit : ~ exists h : D.t -> nat, forall d i,
    ~ UL.equivalent (D.join d i) d -> h (D.join d i) < h d.
Proof.
  intros [h H].
  assert (bound : forall n, n <= h (Some n)).
  { induction n as [|n IH]; [lia |].
    specialize (H (Some (S n)) (Some n)).
    change (~ UL.equivalent (Some (Nat.min (S n) n)) (Some (S n)) ->
      h (Some (Nat.min (S n) n)) < h (Some (S n))) in H.
    rewrite Nat.min_r in H by lia.
    assert (N : ~ UL.equivalent (Some n) (Some (S n))).
    { intros [K _]. apply Nat.leb_le in K. lia. }
    specialize (H N). lia. }
  specialize (bound (h None)).
  specialize (H None (Some (h None)) ltac:(intros [K _]; discriminate)).
  cbn in H. lia.
Qed.

(** After reading [Some n], read the same target again immediately. A
    structural observation can now read [None] and spawn any [n]. During
    execution the target is already materialized, so the second read
    returns the same value without suspending the transfer. *)
Module ExampleSystem (T : TREES E.V D).
  Definition finish := T.Ret None.
  Definition fork := T.Spawn 2 finish.
  Definition emit := T.Side 1 None fork.
  Definition second n (d : D.t) :=
    match d with None => T.Spawn n finish | Some _ => emit end.
  Definition first (d : D.t) :=
    match d with None => emit | Some n => T.Get 0 (second n) end.
  Definition tf (owner : nat) :=
    match owner with 0 => T.Get 0 first | _ => finish end.

  (** [v] is the current store value of unknown 0. Only the second read
      depends on it. The other residuals can resume in any store. *)
  Inductive safe (v : D.t) : T.rhs -> Prop :=
  | Done : safe v finish
  | Spawn : safe v fork
  | Side : safe v emit
  | Read : safe v (T.Get 0 first)
  | Reread n : v = Some n -> safe v (T.Get 0 (second n)).

  Lemma start v owner : safe v (tf owner).
  Proof. destruct owner; constructor. Qed.
  Lemma after_first v : safe v (first v).
  Proof. destruct v; constructor; reflexivity. Qed.

  Module Proof (Sem : Semantics.SEMANTICS E.V D T).
    Example no_structural_support : ~ Sem.structural_support tf [0].
    Proof.
      intro H. destruct (Sem.structural_support_witness H) as [F _].
      pose proof (Sem.system_supported F 0 (Sem.initial_supported F 0 (or_introl eq_refl))) as K.
      assert (Hall : forall n, In n (Sem.support F)).
      { intro n. cbn [tf] in K. inversion K; subst.
        match goal with H : forall v, Sem.rhs_supported _ _ |- _ =>
          specialize (H (Some n)); cbn [first] in H; inversion H; subst end.
        match goal with H : forall v, Sem.rhs_supported _ _ |- _ =>
          specialize (H None); cbn [second] in H; inversion H; subst; assumption end. }
      pose proof (Hall (S (fold_right Nat.max 0 (Sem.support F)))) as Hin. clear Hall.
      assert (bound : forall xs n, In n xs -> n <= fold_right Nat.max 0 xs).
      { induction xs; cbn; [contradiction |]. intros n [-> |Hn]; [lia |].
        specialize (IHxs n Hn); lia. }
      apply bound in Hin. lia.
    Qed.
  End Proof.
End ExampleSystem.

(** Induction on an arbitrary reachable prefix, with no bound on its length. *)
Lemma reachable_safe {C : Type} (next : C -> option C) (inv : C -> Prop)
    (preserve : forall a, inv a ->
      match next a with Some b => inv b | None => True end) a c :
  execution next a c -> inv a -> inv c.
Proof.
  intro H. induction H; intro Ha; [exact Ha |].
  apply IHexecution. pose proof (preserve _ Ha) as Hb. now rewrite H in Hb.
Qed.
