From Stdlib Require Import Arith.PeanoNat Lia Wellfounded.
From TcSolvers Require Import common.Specification.
Set Implicit Arguments.

(** Relationship between inductive stabilization and the usual cutoff on
    streams. The solver proofs never use excluded middle or choice. *)
Section Sequences.
  Context {P A : Type} (eqv : A -> A -> Prop) (u : P -> A -> A -> P * A).
  Hypothesis refl : forall a, eqv a a.
  Hypothesis sym : forall a b, eqv a b -> eqv b a.
  Hypothesis trans : forall a b c, eqv a b -> eqv b c -> eqv a c.

  Local Notation step := (update_step eqv u).
  Local Notation path := (updates eqv u).
  Local Notation same x y := (eqv (snd x) (snd y)).
  Definition change (t s : P * A) := path s t /\ ~ same t s.

  (** Literal iteration, always feeding the returned pair into the next call. *)
  Fixpoint iterate (initial : P * A) (input : nat -> A) (n : nat) : P * A :=
    match n with
    | 0 => initial
    | S k => let s := iterate initial input k in u (fst s) (snd s) (input k)
    end.

  Definition literal_stabilization :=
    forall initial input, let s := iterate initial input in
      exists N, forall n, N <= n -> same (s (S n)) (s n).

  Lemma literal_cutoff : sequence_stabilizes eqv u -> literal_stabilization.
  Proof.
    intros H initial input. apply (H input (iterate initial input)).
    intro n. left. reflexivity.
  Qed.

  (** If equivalent old values yield equal phases and equivalent results,
      retaining an old representative makes no difference to the cutoff.
      This premise is local to this conversion. *)
  Lemma stored_cutoff
      (congruent : forall p d e i, eqv d e ->
        fst (u p d i) = fst (u p e i) /\ eqv (snd (u p d i)) (snd (u p e i))) :
    literal_stabilization -> sequence_stabilizes eqv u.
  Proof.
    intros H input s K. pose (r := iterate (s 0) input).
    assert (E : forall n, fst (r n) = fst (s n) /\ same (r n) (s n)).
    { intro n. induction n as [|n [F V]]; [split; [reflexivity |apply refl] |].
      change (r (S n)) with (u (fst (r n)) (snd (r n)) (input n)).
      rewrite F. destruct (congruent (fst (s n)) _ _ (input n) V) as [Pnext Vnext].
      specialize (K n). unfold update_step in K.
      destruct K as [-> |[L ->]]; [now split |].
      split; [exact Pnext |]. eapply trans; eauto. }
    destruct (H (s 0) input) as [N L]. exists N. intros n B.
    eapply trans; [apply sym, (proj2 (E (S n))) |].
    eapply trans; [apply L, B |apply (proj2 (E n))].
  Qed.

  Lemma segment (input : nat -> A) (s : nat -> P * A)
      (H : forall n, step (s n) (input n) (s (S n))) m n :
    m <= n -> path (s m) (s n).
  Proof.
    revert m. induction n; intros m L; [replace m with 0 by lia; constructor |].
    destruct (Nat.eq_dec m (S n)) as [-> |N]; [constructor |].
    specialize (IHn m ltac:(lia)). specialize (H n).
    generalize (s (S n)) (input n) H. clear H. induction IHn; intros.
    - econstructor 2; [eassumption |constructor].
    - econstructor 2; eauto.
  Qed.

  (** This implication needs no logical assumptions. Even change indices
      selected after seeing the inputs form a well-founded relation. *)
  Theorem sequence_changes_wf (input : nat -> A) (s : nat -> P * A) :
    stabilizes eqv u -> (forall n, step (s n) (input n) (s (S n))) ->
    well_founded (fun n m => m <= n /\ ~ same (s n) (s m)).
  Proof.
    intros W H. refine (wf_incl _ _ _ _ (wf_inverse_image _ _ _ s W)).
    intros n m [L N]. split; [eapply segment; eauto |exact N].
  Qed.

  Hypothesis em : forall B : Prop, B \/ ~ B.

  Lemma cutoff : stabilizes eqv u -> sequence_stabilizes eqv u.
  Proof.
    intros W input s H.
    enough (forall m : nat, exists N, forall n, N <= n -> same (s (S n)) (s n))
      as Hall by exact (Hall 0).
    intro m. induction m as [m IH] using (well_founded_induction (sequence_changes_wf input s W H)).
    destruct (em (exists n, m <= n /\ ~ same (s n) (s m))) as [[n K] |N].
    - exact (IH n K).
    - assert (E : forall n, m <= n -> same (s n) (s m)).
      { intros n L. destruct (em (same (s n) (s m))); [assumption |].
        exfalso; apply N. exists n; auto. }
      exists m. intros n L. eapply trans; [apply E; lia |now apply sym, E].
  Qed.

  (** A non-accessible state must admit a finite prefix to a change with a
      non-accessible successor. Count down that prefix to avoid choosing
      equivalent steps forever. *)
  Definition bad s := ~ Acc change s.
  Inductive pending : nat -> P * A -> Prop :=
  | now s i t : step s i t -> ~ same t s -> bad t -> pending 0 s
  | later n s i t : step s i t -> pending n t -> pending (S n) s.

  Lemma bad_prefix s t : path s t -> bad t -> bad s.
  Proof.
    intros T B H. apply B. destruct (em (same t s)) as [E |N].
    - constructor. intros z [K N]. eapply Acc_inv; [exact H |]. split.
      + clear B H N E. induction T; [assumption |econstructor 2; eauto].
      + intro F. apply N. eapply trans; [exact F |now apply sym].
    - apply (Acc_inv H). now split.
  Qed.

  Lemma progress s : bad s -> exists n, pending n s.
  Proof.
    intro B. destruct (em (exists t, change t s /\ bad t)) as [[t [[T N] K]] |N].
    - clear B. induction T as [s |s i r t H T IH].
      + exfalso; apply N, refl.
      + destruct (em (same r s)) as [L |L].
        * destruct IH as [n G]; [|exact K |].
          { intro M. apply N. eapply trans; [exact M |exact L]. }
          exists (S n). eapply later; eauto.
        * exists 0. eapply now; [exact H |exact L |eapply bad_prefix; eauto].
    - exfalso. apply B. constructor. intros t T.
      destruct (em (Acc change t)); [assumption |exfalso; apply N; exists t; now split].
  Qed.

  Hypothesis dependent_choice : forall (X : Type) (R : X -> X -> Prop),
    (forall x, exists y, R x y) -> forall start : X,
    exists f : nat -> X, f 0 = start /\ forall n, R (f n) (f (S n)).

  Theorem sequence_stabilization_iff :
    stabilizes eqv u <-> sequence_stabilizes eqv u.
  Proof.
    split; [apply cutoff |]. intros H s.
    destruct (em (Acc change s)) as [W |B]; [exact W |exfalso].
    destruct (progress B) as [n K].
    pose (X := {z : nat * (P * A) * A | pending (fst (fst z)) (snd (fst z))}).
    pose (state := fun x : X => snd (fst (proj1_sig x))).
    pose (count := fun x : X => fst (fst (proj1_sig x))).
    pose (input := fun x : X => snd (proj1_sig x)).
    pose (R := fun x y : X => step (state x) (input y) (state y) /\
      (same (state y) (state x) -> count y < count x)).
    assert (serial : forall x, exists y, R x y).
    { intros [[[k r] a] J]. cbn in J. inversion J; subst.
      - match goal with F : bad _ |- _ => destruct (progress F) as [m M] end.
        exists (exist _ (m,t,i) M). unfold R, state, count, input. cbn. tauto.
      - match goal with F : pending ?m t |- _ => exists (exist _ (m,t,i) F) end.
        unfold R, state, count, input. cbn. split; auto. }
    destruct (@dependent_choice X R serial (exist _ (n,s,snd s) K)) as [f [_ F]].
    destruct (H (fun k => input (f (S k))) (fun k => state (f k))
      (fun k => proj1 (F k))) as [N E].
    assert (L : forall k, N <= k -> count (f (S k)) < count (f k))
      by (intros k L; apply (proj2 (F k)), E, L).
    assert (M : forall k, count (f (N + k)) + k <= count (f N)).
    { induction k; [rewrite !Nat.add_0_r; lia |].
      rewrite (Nat.add_succ_r N k). specialize (L (N + k) ltac:(lia)). lia. }
    specialize (M (S (count (f N)))). lia.
  Qed.
End Sequences.
