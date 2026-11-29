From Stdlib Require Import List Arith.PeanoNat.
From TcSolvers Require Import common.PartialBounds common.instances.Chain.
Import ListNotations.
Set Implicit Arguments.

Module E := Chain.
Module CS := ConstraintSystems.Make E.V E.D.
Module Sem := ConstraintSemantics.Make E.V E.D CS.
Module Bounds := PartialBounds.Make E.V E.D CS Sem E.DL.
Import Sem.Observation.

Definition empty_values : Sem.partial_valuation := fun _ => None.
Definition singleton : Sem.partial_valuation := fun x =>
  match x with 0 => Some E.D.Bot | _ => None end.
Definition bottom_result : Sem.observation :=
  {| observed_direct := E.D.Bot; observed_reads := [];
     observed_sides := []; observed_spawns := [] |}.
Definition read_result : Sem.observation :=
  {| observed_direct := E.D.Bot; observed_reads := [(0, E.D.Bot)];
     observed_sides := []; observed_spawns := [] |}.

Example missing_read_is_invalid :
  ~ Sem.valid_observation empty_values (CS.Get 0 (fun _ => CS.Ret E.D.Bot)) read_result.
Proof.
  intros [_ Hreads]. specialize (Hreads 0 E.D.Bot (or_introl eq_refl)). discriminate.
Qed.

Example defined_bottom_read_is_valid :
  Sem.valid_observation singleton (CS.Get 0 (fun _ => CS.Ret E.D.Bot)) read_result.
Proof.
  split.
  - exact (@Sem.ObserveGet 0 E.D.Bot (fun _ => CS.Ret E.D.Bot)
      bottom_result (Sem.ObserveRet E.D.Bot)).
  -
  intros x v [Heq |[]]. inversion Heq; reflexivity.
Qed.

Definition repeated_reads := CS.Get 0 (fun _ => CS.Get 0 (fun _ => CS.Ret E.D.Bot)).
Definition inconsistent_result : Sem.observation :=
  {| observed_direct := E.D.Bot; observed_reads := [(0, E.D.Bot); (0, E.D.One)];
     observed_sides := []; observed_spawns := [] |}.

Example structural_reads_can_disagree : Sem.rhs_observes repeated_reads inconsistent_result.
Proof.
  apply Sem.ObserveGet with (result :=
    {| observed_direct := E.D.Bot; observed_reads := [(0, E.D.One)];
       observed_sides := []; observed_spawns := [] |}).
  apply Sem.ObserveGet with (result := bottom_result). constructor.
Qed.

Example disagreeing_reads_are_never_valid : forall values,
  ~ Sem.valid_observation values repeated_reads inconsistent_result.
Proof.
  intros values [_ Hreads].
  pose proof (Hreads 0 E.D.Bot (or_introl eq_refl)).
  pose proof (Hreads 0 E.D.One (or_intror (or_introl eq_refl))). congruence.
Qed.

(** Excluded owners have non-bottom constraints. They impose no obligations
    on the singleton solution, which is least even among infinite domains. *)
Definition excluded_owners owner : CS.rhs :=
  match owner with 0 => CS.Ret E.D.Bot | _ => CS.Ret E.D.Top end.

Example excluded_owners_do_not_constrain_solution :
  Sem.post_solution excluded_owners [0] singleton.
Proof.
  split.
  - intros root [<- |[]]. exists E.D.Bot; reflexivity.
  - intros owner value Hlookup. destruct owner; cbn in Hlookup; [|discriminate].
    inversion Hlookup; subst value. exists bottom_result.
    split; [split; [constructor |intros x v Hin; contradiction] |].
    split; [reflexivity |split; intros; contradiction].
Qed.

Example singleton_is_least_across_domains : Sem.least_solution excluded_owners [0] singleton.
Proof.
  split; [exact excluded_owners_do_not_constrain_solution |].
  intros upper [Hroots _] owner value Hlookup.
  destruct owner; cbn in Hlookup; [|discriminate]. inversion Hlookup; subst value.
  destruct (Hroots 0 (or_introl eq_refl)) as [candidate Hcandidate].
  exists candidate. split; [exact Hcandidate |apply E.DL.bottom_least].
Qed.

Definition infinite_upper : Sem.partial_valuation := fun _ => Some E.D.Top.

Example infinite_domain_candidate : Sem.post_solution excluded_owners [0] infinite_upper.
Proof.
  split; [intros; exists E.D.Top; reflexivity |].
  intros owner value Hlookup. inversion Hlookup; subst value.
  destruct owner.
  - exists bottom_result. split; [split; [constructor |intros x v Hin; contradiction]
      |split; [reflexivity |split; intros; contradiction]].
  - exists {| observed_direct := E.D.Top; observed_reads := [];
      observed_sides := []; observed_spawns := [] |}.
    split; [split; [constructor |intros x v Hin; contradiction]
      |split; [reflexivity |split; intros; contradiction]].
Qed.

Example comparison_to_infinite_domain : Sem.solution_le singleton infinite_upper.
Proof.
  exact (proj2 singleton_is_least_across_domains infinite_upper infinite_domain_candidate).
Qed.

Example bottom_default_does_not_define_missing_entries :
  Sem.default_value singleton 1 = E.D.Bot /\ ~ Sem.defined singleton 1.
Proof. split; [reflexivity |intros [v Hlookup]; discriminate]. Qed.

Definition effectful owner : CS.rhs :=
  match owner with
  | 0 => CS.Side 1 E.D.One (CS.Ret E.D.Bot)
  | _ => CS.Ret E.D.Bot
  end.
Definition effectful_values : Sem.partial_valuation := fun x =>
  match x with 0 => Some E.D.Bot | 1 => Some E.D.One | _ => None end.

Example bottom_owner_can_emit_nonbottom_side : Sem.post_solution effectful [0] effectful_values.
Proof.
  split; [intros root [<- |[]]; exists E.D.Bot; reflexivity |].
  intros owner value Hlookup. destruct owner as [|[|owner]]; cbn in Hlookup;
    try discriminate; inversion Hlookup; subst value.
  - exists {| observed_direct := E.D.Bot; observed_reads := [];
      observed_sides := [(1, E.D.One)]; observed_spawns := [] |}.
    split; [split; [apply Sem.ObserveSide with (result := bottom_result); constructor
      |intros x v Hin; contradiction] |].
    split; [reflexivity |split; [|intros x Hin; contradiction]].
    intros x v [Heq |[]]. inversion Heq; subst.
    exists E.D.One. split; reflexivity.
  - exists bottom_result.
    split; [split; [constructor |intros x v Hin; contradiction] |].
    split; [reflexivity |split; intros; contradiction].
Qed.

Print Assumptions Sem.valid_observation_unique.
Print Assumptions Sem.rhs_supported_observations.
Print Assumptions Bounds.post_solution_code.
Print Assumptions singleton_is_least_across_domains.
