From TcSolvers Require Export common.JoinUpdate solvers.slr.common.DiscoveryOrderLaws.
From TcSolvers Require Export common.instances.Chain solvers.slr.simple.Theorems.
From TcSolvers Require Import common.tests.ModelContracts.

Module E := Chain.
Module Rk := ListDiscoveryOrder E.V.
Module RankLaws := ListDiscoveryOrderLaws E.V.
Module RankFinite := ListFiniteDiscoveryOrderLaws E.V.
Module Correct := Theorems.Correctness E.V E.D E.U E.S E.M Rk
  RankLaws RankFinite E.DL E.UL E.SL E.ML.

Module U := JoinUpdate E.V E.D.
Module UL := JoinUpdateLaws E.V E.D E.DL E.Height.
Module JoinCorrect := Theorems.Correctness E.V E.D U E.S E.M Rk
  RankLaws RankFinite E.DL UL E.SL E.ML.
Module UBL := JoinUpdateUpperBoundLaws E.V E.D E.DL.
Module Least := Theorems.Leastness E.V E.D U E.S E.M Rk
  RankLaws RankFinite E.DL UL UBL E.SL E.ML.

(** This client must type-check for arbitrary lawful parameters. *)
Module StoreContracts (V : VAR) (D : DOMAIN) (U : UPDATE V D)
  (S : SET V) (M : MAP V) (Ranks : DISCOVERY_ORDER V)
  (RL : STABLE_DISCOVERY_ORDER_LAWS V Ranks)
  (RF : FINITE_DISCOVERY_ORDER_LAWS V Ranks RL)
  (DL : DOMAIN_LAWS D) (UL : UPDATE_LAWS V D U)
  (SL : SET_LAWS V S) (ML : MAP_LAWS V M).
  Module C := Theorems.Correctness V D U S M Ranks RL RF DL UL SL ML.
  Module State. Definition t := C.R.state. End State.
  Module Correct := ModelContracts.Correctness V D M C.R.ConstraintSystem C.Sem State C.

  Module WithUpperBound (UBL : UPPER_BOUND_UPDATE_LAWS V D U).
    Module L := Theorems.Leastness V D U S M Ranks RL RF DL UL UBL SL ML.
    Module State. Definition t := L.R.state. End State.
    Module Least := ModelContracts.Leastness V D M L.R.ConstraintSystem L.Sem State L.
  End WithUpperBound.
End StoreContracts.
