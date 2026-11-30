From TcSolvers Require Export common.Specification.

(** Restrict an internal semantic instance to its public mathematical model. *)
Module Make (V : VAR) (D : DOMAIN) (CS : Specification.TREES V D)
  (Model : Specification.MODEL V D CS).
  Include Model.
End Make.
