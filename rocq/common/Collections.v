From Stdlib Require Import List.
From TcSolvers Require Export common.Interfaces.

Import ListNotations.
Set Implicit Arguments.

(** Persistent sets and maps for the executable reference solvers. *)

Module ListSet (V : VAR).
  Definition t := list V.t.
  Definition empty : t := [].

  Definition mem (x : V.t) (xs : t) : bool :=
    if List.in_dec V.eq_dec x xs then true else false.

  Definition add (x : V.t) (xs : t) : t :=
    if List.in_dec V.eq_dec x xs then xs else x :: xs.

  Definition elements (xs : t) : list V.t := xs.
End ListSet.

Module AssocMap (V : VAR).
  Definition t (A : Type) := list (V.t * A).
  Definition empty (A : Type) : t A := [].

  Fixpoint lookup {A : Type} (m : t A) (x : V.t) : option A :=
    match m with
    | [] => None
    | (y, value) :: rest =>
        if V.eq_dec x y then Some value else lookup rest x
    end.

  Fixpoint update {A : Type} (m : t A) (x : V.t) (value : A) : t A :=
    match m with
    | [] => [(x, value)]
    | (y, old) :: rest =>
        if V.eq_dec x y
        then (y, value) :: rest
        else (y, old) :: update rest x value
    end.

  Fixpoint values {A : Type} (m : t A) : list A :=
    match m with
    | [] => []
    | (_, value) :: rest => value :: values rest
    end.
End AssocMap.
