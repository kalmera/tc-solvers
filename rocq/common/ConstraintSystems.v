From TcSolvers Require Export common.Interfaces.

Set Implicit Arguments.

(** The shared semantics uses well-founded transfer trees, including their
    induction principle and distinct constructors. *)
Module Type S (V : VAR) (D : DOMAIN).
  Inductive rhs : Type :=
  | Ret : D.t -> rhs
  | Get : V.t -> (D.t -> rhs) -> rhs
  | Side : V.t -> D.t -> rhs -> rhs
  | Spawn : V.t -> rhs -> rhs.
  Definition system := V.t -> rhs.
End S.

(** Constraint systems shared by all solver variants. *)
Module Make (V : VAR) (D : DOMAIN).

  Inductive rhs : Type :=
  | Ret : D.t -> rhs
  | Get : V.t -> (D.t -> rhs) -> rhs
  | Side : V.t -> D.t -> rhs -> rhs
  | Spawn : V.t -> rhs -> rhs.

  Definition system := V.t -> rhs.

End Make.
