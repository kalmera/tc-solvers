From Stdlib Require Import Wellfounded Wf_nat.
From TcSolvers Require Import common.Specification.

Set Implicit Arguments.

(** The join update performs ordinary Kleene iteration: it retains
    the old value and joins in the newly computed input. *)
Module JoinUpdate (V : VAR) (D : DOMAIN) <: UPDATE V D.
  Definition phase : Type := unit.
  Definition initial_phase (_ : bool) (_ : V.t) : phase := tt.
  Definition update
    (_ : bool) (_ : V.t) (_ : phase) (old input : D.t) : phase * D.t :=
    (tt, D.join old input).
End JoinUpdate.

Module JoinUpdateCoreLaws
  (V : VAR)
  (D : DOMAIN)
  (DL : DOMAIN_LAWS D).

  Module U := JoinUpdate V D.

  Definition equivalent (left right : D.t) : Prop :=
    D.leq left right = true /\ D.leq right left = true.

  Definition update_sound :
    forall is_side variable phase old input,
      D.leq input
        (snd (U.update is_side variable phase old input)) = true.
  Proof. intros. apply DL.join_upper_right. Qed.

  Definition ascent (later earlier : D.t) :=
    D.leq earlier later = true /\ ~ equivalent later earlier.

  Lemma join_stabilizes : well_founded ascent ->
    forall b x, stabilizes equivalent (U.update b x).
  Proof.
    intros W b x.
    refine (wf_incl _ _ _ _ (wf_inverse_image _ _ _ (@snd U.phase D.t) W)).
    intros last first [Hpath Hneq]. split; [|exact Hneq].
    clear Hneq. induction Hpath as [s |s i t last Hstep _ IH].
    - apply DL.leq_refl.
    - eapply DL.leq_trans; [|exact IH]. destruct Hstep as [-> |[_ ->]].
      + apply DL.join_upper_left.
      + apply DL.leq_refl.
  Qed.
End JoinUpdateCoreLaws.

(** Finite height remains one way to establish stabilization of join. *)
Module JoinUpdateLaws (V : VAR) (D : DOMAIN) (DL : DOMAIN_LAWS D)
  (FH : FINITE_HEIGHT_LAWS D DL).
  Include JoinUpdateCoreLaws V D DL.

  Lemma update_stabilizes : forall b x, stabilizes equivalent (U.update b x).
  Proof.
    apply join_stabilizes.
    refine (wf_incl _ _ _ _ (well_founded_ltof _ FH.remaining_height)).
    intros later earlier [Hle Hneq]. apply FH.strict_ascent_decreases; assumption.
  Qed.
End JoinUpdateLaws.

Module JoinUpdateUpperBoundLaws
  (V : VAR) (D : DOMAIN) (DL : DOMAIN_LAWS D).

  Module U := JoinUpdate V D.

  Definition update_preserves_upper_bound :
    forall is_side variable phase old input upper,
      D.leq old upper = true ->
      D.leq input upper = true ->
      D.leq
        (snd (U.update is_side variable phase old input)) upper = true.
  Proof. intros. cbn. now apply DL.join_least. Qed.
End JoinUpdateUpperBoundLaws.
