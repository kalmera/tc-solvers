From TcSolvers Require Export common.JoinUpdate solvers.slr.common.DiscoveryOrderLaws.
From TcSolvers Require Export common.instances.Chain solvers.slr.narrowing_fixed_point.Theorems.

  Module E := Chain.
  Module Fixed := Theorems.Make E.V E.D E.WN.
  (** Keep the instantiated credit definition explicit for independent checking. *)
  Module FixedUL.
    Include E.UpdateLaws Fixed.U.
  End FixedUL.
  Module FixedLaws := Fixed.WithLaws E.DL E.WNL E.WS FixedUL.
  Module FixedCells := FixedLaws.WithCollections E.S E.M Core.AllEnabledFeatures E.SL E.ML.
  Module U := JoinUpdate E.V E.D.
  Module UL := JoinUpdateLaws E.V E.D E.DL E.Height.
  Module UBL := JoinUpdateUpperBoundLaws E.V E.D E.DL.
  Module Least := Theorems.LeastSolutionMake E.V E.D U E.S E.M Core.AllEnabledFeatures E.DL UL UBL E.SL E.ML.

