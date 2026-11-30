From TcSolvers Require Export common.JoinUpdate solvers.slr.common.DiscoveryOrderLaws.
From TcSolvers Require Export common.instances.Chain solvers.slr.narrowing_fixed_point.Theorems.

  Module E := Chain.
  Module Fixed := Theorems.Make E.V E.D E.WN.
  Module FixedUL := E.UpdateLaws Fixed.U.
  Module FixedLaws := Fixed.WithLaws E.DL E.WNL E.WS FixedUL.
  Module FixedCells := FixedLaws.WithCollections E.S E.M Base.AllEnabledFeatures E.SL E.ML.
  Definition fixed_run := FixedCells.successful_run_fixedpoint eq_refl.
  Module U := JoinUpdate E.V E.D.
  Module UL := JoinUpdateLaws E.V E.D E.DL E.Height.
  Module UBL := JoinUpdateUpperBoundLaws E.V E.D E.DL.
  Module Least := Theorems.LeastSolutionMake E.V E.D U E.S E.M Base.AllEnabledFeatures E.DL UL UBL E.SL E.ML.

