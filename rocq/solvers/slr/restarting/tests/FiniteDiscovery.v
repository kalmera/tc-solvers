From Stdlib Require Import List Bool Arith.PeanoNat.
From TcSolvers Require Import solvers.slr.restarting.Theorems common.tests.Generalization.
Import ListNotations.
Set Implicit Arguments.

Module Ranks := ListDiscoveryOrder E.V.
Module RL := ListDiscoveryOrderLaws E.V.
Module RF := ListFiniteDiscoveryOrderLaws E.V.
Module Client := Theorems.Correctness
  E.V D U E.S E.M Ranks Restarting.AllEnabledFeatures RL RF DL UL E.SL E.ML.
Import Client.

Module System. Include ExampleSystem R.ConstraintSystem. End System.
Module Witness. Include System.Proof Internal.Sem. End Witness.
Import System.

(** A suspended read must be the first read. Suspended side and spawn
    continuations must be safe regardless of the value upon return. *)
Fixpoint stack k : Prop :=
  match k with
  | R.KLoop | R.KSeedLoop _ => True
  | R.KDead _ _ _ rest | R.KDrain _ rest => stack rest
  | R.KAfterGet _ t f rest => t = 0 /\ f = first /\ stack rest
  | R.KAfterSide _ b rest | R.KAfterSpawn _ b rest => (forall v, safe v b) /\ stack rest
  end.
Definition invariant c :=
  match R.cfg_control c with
  | R.RunLoop | R.RunSeeds _ | R.RunSeedLoop _ => True
  | R.StartEpisode _ k | R.Return k | R.RunDead _ _ _ k
  | R.RunCommit _ _ k | R.RunDrain _ k => stack k
  | R.RunRhs _ b k => safe (R.sigma_value (R.cfg_state c) 0) b /\ stack k
  end.

Lemma after_get st fr k : stack k ->
  let '(s, f, v) := R.complete_get st fr 0 in
  invariant {| R.cfg_state := s; R.cfg_control := R.RunRhs f (first v) k |}.
Proof.
  intro K. unfold R.complete_get. split; [apply after_first |exact K].
Qed.

Lemma preserve c : invariant c ->
  match R.next_config tf c with Some c' => invariant c' | None => True end.
Proof.
  destruct c as [st ctrl]; destruct ctrl as [|rs|rs|o k|fr b k|fr d pending k|fr d k|fr k|k];
    cbn [invariant R.next_config R.cfg_state R.cfg_control]; intro H.
  - destruct (R.queue_pop _) as [[? ?]|]; exact I.
  - destruct rs as [|x xs]; [exact I |].
    destruct (R.is_materialized _ _); exact I.
  - destruct (R.queue_pop _) as [[? ?]|]; exact I.
  - split; [apply start |exact H].
  - destruct H as [B K]. destruct B.
    + exact K.
    + cbn [fork]. destruct (R.is_materialized _ _); [|destruct (R.rank_lt _ _ _)];
        split; try exact K; try intro; constructor.
    + cbn [emit]. destruct (R.record_side_input fr 1 None) as [fr1 input].
      destruct (R.write_side_contribution _ _ _ _) as [s changed].
      unfold R.continue_side. destruct (orb _ _); [destruct (andb _ _) |];
        split; try exact K; try intro; constructor.
    + destruct (andb _ _); [repeat split; auto |apply after_get, K].
    + assert (M : R.is_materialized (R.observe st 0) 0 = true).
      { rewrite Internal.observe_materialized. unfold R.is_materialized, R.sigma_value in *.
        destruct (E.M.lookup (R.sigma st) 0); [reflexivity |discriminate]. }
      rewrite M. cbn [negb andb].
      destruct (R.complete_get (R.observe st 0) fr 0) as [[s f] v] eqn:G.
      pose proof (@Internal.read_value s 0 v (proj1 (Internal.get_watches_target G))) as V.
      rewrite (@Internal.get_sigma_value _ _ _ _ _ _ 0 G), Internal.value_observe, H in V.
      rewrite <- V. split; [constructor |exact K].
  - destruct pending as [|t ts]; [exact H |].
    destruct (E.S.mem _ _); [exact H |].
    destruct (R.write_side_contribution _ _ _ _) as [s changed].
    unfold R.continue_dead. destruct (orb _ _); [destruct (andb _ _) |]; exact H.
  - destruct (R.set_value _ _ _) as [s f]. exact H.
  - destruct (R.queue_peek _) as [x|]; [|exact H].
    destruct (E.V.eq_dec _ _).
    + destruct (R.queue_pop _) as [[? ?]|]; [split; [apply start |exact H] |exact I].
    + destruct (R.rank_lt _ _ _); [|exact H].
      destruct (R.queue_pop _) as [[? ?]|]; [exact H |exact I].
  - destruct k; cbn [stack] in H; try exact H.
    + destruct H as [-> [-> K]]. apply after_get, K.
    + split; [apply H |apply H].
    + split; [apply H |apply H].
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
