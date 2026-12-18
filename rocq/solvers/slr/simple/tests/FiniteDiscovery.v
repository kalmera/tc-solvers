From Stdlib Require Import List Bool Arith.PeanoNat.
From TcSolvers Require Import solvers.slr.simple.Theorems common.tests.Generalization.
Import ListNotations.
Set Implicit Arguments.

Module Ranks := ListDiscoveryOrder E.V.
Module RL := ListDiscoveryOrderLaws E.V.
Module RF := ListFiniteDiscoveryOrderLaws E.V.
Module Client := Theorems.Correctness
  E.V D U E.S E.M Ranks RL RF DL UL E.SL E.ML.
Import Client.

Module System. Include ExampleSystem R.ConstraintSystem. End System.
Module Witness. Include System.Proof Internal.Sem.ConstraintSemantics. End Witness.
Import System.

(** A suspended read must be the first read. Suspended side and spawn
    continuations must be safe regardless of the value upon return. *)
Fixpoint stack k : Prop :=
  match k with
  | R.KLoop | R.KSeedLoop _ => True
  | R.KSolveOneLoop _ rest => stack rest
  | R.KAfterGet _ t f rest => R.handle_variable t = 0 /\ f = first /\ stack rest
  | R.KAfterSide _ b rest | R.KAfterSpawn _ b rest => (forall v, safe v b) /\ stack rest
  end.
Definition invariant c :=
  match R.cfg_control c with
  | R.RunLoop | R.RunSeeds _ | R.RunSeedLoop _ => True
  | R.RunSolveOne _ k | R.RunSolveOneLoop _ k => stack k
  | R.RunRhs _ b k => safe (R.sigma_value (R.cfg_state c) 0) b /\ stack k
  | R.AfterGet _ t f k => R.handle_variable t = 0 /\ f = first /\ stack k
  | R.AfterSide _ b k | R.AfterSpawn _ b k => (forall v, safe v b) /\ stack k
  end.

Lemma preserve c : invariant c ->
  match R.next_config tf c with Some c' => invariant c' | None => True end.
Proof.
  destruct c as [st ctrl]; destruct ctrl as [|rs|rs|o k|o k|o b k|o t f k|o b k|o b k];
    cbn [invariant R.next_config R.cfg_state R.cfg_control]; intro H.
  - destruct (R.queue_pop _) as [[? ?]|]; exact I.
  - destruct rs as [|x xs]; [exact I |].
    destruct (R.observe st x) as [s h]. destruct (E.S.mem x _); exact I.
  - destruct (R.queue_pop _) as [[? ?]|]; exact I.
  - split; [apply start |exact H].
  - destruct (R.owner_may_still_be_queued st o).
    + destruct (R.queue_pop _) as [[h q]|]; [|exact I].
      destruct (E.V.eq_dec _ _); exact H.
    + destruct (D.leq _ _); [destruct k; exact H |exact I].
  - destruct H as [B K]. destruct B.
    + exact K.
    + cbn [fork]. destruct (R.observe st 2) as [s t].
      destruct (R.is_materialized s 2); [|destruct (Nat.ltb _ _)];
        split; try exact K; try intro; constructor.
    + cbn [emit]. destruct (R.observe st 1) as [s t].
      destruct (orb _ _); [destruct (andb _ _) |];
        split; try exact K; try intro; constructor.
    + destruct (R.observe st 0) as [s t] eqn:Obs.
      destruct (R.is_materialized s 0); [|destruct (Nat.ltb _ _)].
      * split; [apply after_first |exact K].
      * split; [exact (@Internal.observed_handle_variable st 0 s t Obs) |auto].
      * split; [apply after_first |exact K].
    + unfold R.observe. destruct (R.Ranking.observe (R.ranking st) 0) as [r rank].
      assert (M : R.is_materialized (R.with_ranking st r) 0 = true).
      { change (R.is_materialized st 0 = true).
        unfold R.is_materialized, R.sigma_value in *.
        destruct (E.M.lookup (R.sigma st) 0); [reflexivity |discriminate]. }
      rewrite M, Internal.Payment.sigma_value_get_ready.
      change (R.sigma_value (R.with_ranking st r) 0) with (R.sigma_value st 0).
      rewrite H. split; [constructor |exact K].
  - destruct H as [T [-> K]]. destruct (R.is_materialized _ _); [|exact I].
    rewrite T. split; [apply after_first |exact K].
  - split; [apply H |apply H].
  - split; [apply H |apply H].
Qed.

Example finite : Finite tf [0].
Proof.
  exists [0;1;2]. intros x [[<- |[]] |[c [H E]]]; [now left |].
  pose proof (@reachable_safe _ _ invariant preserve _ _ H I) as K.
  destruct c as [st ctrl]; destruct ctrl;
    cbn [current_target R.cfg_control] in E; try discriminate.
  destruct K as [B _]. inversion B; subst; inversion E; subst; cbn; auto.
Qed.
Example terminates : Terminates tf [0].
Proof. exact (termination finite). Qed.
Print Assumptions finite.
Print Assumptions terminates.
