From Stdlib Require Import List.
From TcSolvers Require Import common.Specification common.BoxUpdate solvers.slr.common.DiscoveryOrderLaws solvers.slr.restarting.proofs.Proofs.
Import ListNotations.
Set Implicit Arguments.
Module Make (V : VAR) (D : DOMAIN) (WN : WIDEN_NARROW D).
  Module U := OneBoxUpdate V D WN.
  Module WithLaws (DL : DOMAIN_LAWS D) (WNL : WIDEN_NARROW_LAWS D WN)
    (UL : UPDATE_LAWS V D U).
    Module WithCollections (S : SET V) (M : MAP V) (Features : Restarting.FEATURES)
      (SL : SET_LAWS V S) (ML : MAP_LAWS V M).
      Module Ranks := ListDiscoveryOrder V.
      Module RL := ListDiscoveryOrderLaws V.
      Module RF := ListFiniteDiscoveryOrderLaws V.
      Module Internal := Proofs.Make V D U S M Ranks Features RL RF DL UL SL ML.
      Module Sem.
        Include Internal.Sem.
        Module R := Internal.R.
        Module ConstraintSyntax := Internal.Syntax.
        Definition step := Internal.step.
        Definition steps := Internal.steps.
        Definition StepsRefl := Internal.steps_refl.
        Definition StepsStep := Internal.steps_cons.
        Definition quiescent (st : R.state) := R.queue_peek (R.queue st) = None.
        Definition terminal_config := Internal.terminal.
        Definition terminates_to tf roots final :=
          steps tf (R.initial_config roots) (terminal_config final) /\ quiescent final.
        Definition rhs_observes_spawns_supported := Internal.supported_spawns.
        Definition observes_at_deterministic := Internal.observation_unique.
      End Sem.
      Module R := Internal.R.
          Module Spec := Internal.PartialSpec.
      Include Spec.
      Definition discovery : Internal.first_discovery_laws.
      Proof.
        constructor.
        - intros order target next rank variable Hobserve [variable_rank Hlookup].
          unfold Ranks.observe in Hobserve; destruct (Ranks.lookup order target) eqn:Htarget; inversion Hobserve; subst next rank.
          + right; exists variable_rank; exact Hlookup.
          + cbn in Hlookup; destruct (V.eq_dec variable target) as [Heq|Hneq].
            * left; exact Heq.
            * right; exists variable_rank; exact Hlookup.
        - intros order target next rank owner old_rank Hvalid Hfresh Howner Hobserve.
          destruct (@RL.observe_fresh order target next rank Hfresh Hobserve) as [-> _].
          exact (@RL.lookup_bound order owner old_rank Hvalid Howner).
      Qed.
      Definition phases : Internal.ordinary_phase_laws.
      Proof.
        refine {| Internal.phase_safe := U.avoids_fallback;
          Internal.phase_narrowing := fun phase => phase = U.BoxN |}.
        - apply U.initial_avoids_fallback.
        - intros owner Hnarrow; discriminate.
        - intros owner phase old input Hsafe Hinput;
            exact (@U.admissible_update_avoids_fallback false owner phase old input Hsafe Hinput).
        - intros owner phase old input Hsafe Hnarrow; destruct phase;
            cbn [U.update] in Hnarrow; destruct (D.leq input old) eqn:Hle; try discriminate; reflexivity.
        - intros owner phase old input Hsafe Hinput; destruct phase; [| |exfalso; apply Hsafe; reflexivity];
            cbn [U.update]; rewrite Hinput; apply WNL.narrow_upper; exact Hinput.
      Defined.
      Lemma update_narrow owner phase old input : Internal.phase_safe phases phase ->
        D.leq input old = true -> snd (U.update false owner phase old input) = WN.narrow old input.
      Proof.
        intros Hsafe Hinput; destruct phase; [| |exfalso; apply Hsafe; reflexivity];
          cbn [U.update]; rewrite Hinput; reflexivity.
      Qed.
      Definition narrowing_fixed := narrowing_fixed_with WN.narrow (fun _ _ direct => direct).
      Definition control_avoids_fallback := Internal.control_avoids_fallback phases.
      Definition avoids_fallback (tf : R.ConstraintSystem.system) (roots : list V.t) :=
        forall c, Sem.steps tf (R.initial_config roots) c -> control_avoids_fallback (R.cfg_control c).
      (** Fallback avoidance and narrowing fixedness for finite ordinary systems. *)


      (** Fallback avoidance and successful-run fixedness also hold without
          a finite-system premise. *)
      Definition ordinary_avoids_fallback := @Internal.ordinary_avoids_fallback discovery phases.
      Definition successful_run_fixed := @Internal.successful_run_fixed discovery phases WN.narrow
        WNL.narrow_lower WNL.narrow_upper update_narrow.
      Theorem total_fixed tf roots : Features.recompute_controlled = true ->
        Sem.finite_support tf roots -> monotonic_system tf -> no_side_effects tf ->
        exists fuel final, R.solve_fuel fuel tf roots = Some final /\
          correct_final_state tf roots final /\ narrowing_fixed tf final.
      Proof.
        intros Hon Hsupport Hmono Hpure.
        destruct (Internal.Sem.finite_support_constructor_witness Hsupport) as [finite _].
        destruct (@Internal.sufficient_fuel tf roots finite) as [fuel [final Hrun]].
        exists fuel, final; split; [exact Hrun |split].
        - exact (@Internal.successful_run_partial_correct fuel tf roots final Hrun).
        - exact (@Internal.successful_run_fixed discovery phases WN.narrow
            WNL.narrow_lower WNL.narrow_upper update_narrow fuel tf roots final Hon Hmono Hpure Hrun).
      Qed.
    
Fixpoint suspended_phase_values (k : R.continuation) : list U.phase :=
  match k with
  | R.KLoop | R.KSeedLoop _ => []
  | R.KAfterGet fr _ _ rest | R.KAfterSide fr _ rest | R.KAfterSpawn fr _ rest
  | R.KDead fr _ _ rest | R.KDrain fr rest => R.frame_phase fr :: suspended_phase_values rest
  end.
Definition owner_phases (c : R.config) : list U.phase :=
  match R.cfg_control c with
  | R.RunLoop | R.RunSeeds _ | R.RunSeedLoop _ => []
  | R.StartEpisode _ k | R.Return k => suspended_phase_values k
  | R.RunRhs fr _ k | R.RunDead fr _ _ k | R.RunCommit fr _ k | R.RunDrain fr k =>
      R.frame_phase fr :: suspended_phase_values k
  end.
Lemma suspended_phase_values_safe k : Internal.continuation_avoids_fallback phases k ->
  Forall (fun phase => phase <> U.Widen) (suspended_phase_values k).
Proof.
  induction k; cbn [suspended_phase_values Internal.continuation_avoids_fallback]; intro H; try solve [constructor].
  all: destruct H as [Hphase Hrest]; constructor; [exact Hphase |apply IHk; exact Hrest].
Qed.
Lemma owner_phase_values_safe c : Internal.control_avoids_fallback phases (R.cfg_control c) ->
  Forall (fun phase => phase <> U.Widen) (owner_phases c).
Proof.
  destruct c as [st ctrl]; destruct ctrl;
    cbn [owner_phases R.cfg_control Internal.control_avoids_fallback]; intro H;
    try solve [constructor |apply suspended_phase_values_safe; exact H].
  all: destruct H as [Hphase Hrest]; constructor; [exact Hphase |apply suspended_phase_values_safe; exact Hrest].
Qed.
Theorem public_avoids_fallback tf roots : monotonic_system tf ->
  no_side_effects tf ->
  Specification.avoids_fallback (R.next_config tf) (R.initial_config roots) owner_phases U.Widen.
Proof.
  intros Hmono Hpure c Hpath.
  assert (Hconvert : forall a b, Specification.execution (R.next_config tf) a b -> Internal.steps tf a b).
  { intros a b H; induction H; [constructor |econstructor; eauto]. }
  apply owner_phase_values_safe.
  exact (@ordinary_avoids_fallback tf roots Hmono Hpure c (Hconvert _ _ Hpath)).
Qed.

      (** Shared-observation form of the precision guarantees. *)
      Theorem successful_run_model_fixed : Features.recompute_controlled = true ->
        forall fuel tf roots final, Sem.monotonic_system tf ->
        Sem.no_side_effects tf ->
        R.solve_fuel fuel tf roots = Some final ->
        Sem.narrowing_fixed_with WN.narrow (fun _ direct => direct)
          tf (fun x => M.lookup (R.sigma final) x).
      Proof.
        intros Hon fuel tf roots final Hmono Hpure Hrun.
        refine (@Spec.fixed_to_model _ WN.narrow
          (fun _ _ direct => direct) tf final _); [intros; reflexivity |].
        exact (@successful_run_fixed fuel tf roots final Hon Hmono Hpure Hrun).
      Qed.

      Theorem total_model_fixed tf roots :
        Features.recompute_controlled = true -> Sem.finite_support tf roots ->
        Sem.monotonic_system tf ->
        Sem.no_side_effects tf ->
        exists fuel final, R.solve_fuel fuel tf roots = Some final /\
          Sem.post_solution tf roots (fun x => M.lookup (R.sigma final) x) /\
          Sem.narrowing_fixed_with WN.narrow (fun _ direct => direct)
          tf (fun x => M.lookup (R.sigma final) x).
      Proof.
        intros Hon Hsupport Hmono Hpure.
        destruct (@total_fixed tf roots Hon Hsupport Hmono Hpure)
          as [fuel [final [Hrun [Hcorrect _]]]].
        exists fuel, final; split; [exact Hrun |split; [exact Hcorrect |]].
        eapply successful_run_model_fixed; eauto.
      Qed.

End WithCollections.
  End WithLaws.
End Make.
