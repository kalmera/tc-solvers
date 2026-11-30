From TcSolvers Require Export common.JoinUpdate solvers.slr.common.DiscoveryOrderLaws.
From TcSolvers Require Export common.instances.Chain solvers.slr.restarting.Theorems.

  Module E := Chain.
  Module Rk := ListDiscoveryOrder E.V.
  Module RankLaws := ListDiscoveryOrderLaws E.V.
  Module RankFinite := ListFiniteDiscoveryOrderLaws E.V.
  Module Correct := Theorems.Make E.V E.D E.U E.S E.M Rk Restarting.AllEnabledFeatures
    RankLaws RankFinite E.DL E.UL E.SL E.ML.
  Module U := JoinUpdate E.V E.D.
  Module UL := JoinUpdateLaws E.V E.D E.DL E.Height.
  Module UBL := JoinUpdateUpperBoundLaws E.V E.D E.DL.
  Module Least := Theorems.LeastSolutionMake E.V E.D U E.S E.M Rk Restarting.AllEnabledFeatures
    RankLaws RankFinite E.DL UL UBL E.SL E.ML.
  Module IE := Chain.
  Module Fixed := Theorems.OrdinaryFixedPointMake IE.V IE.D IE.WN.
  Module FixedUL := IE.UpdateLaws Fixed.U.
  Module FixedLaws := Fixed.WithLaws IE.DL IE.WNL FixedUL.
  Module Ordinary := FixedLaws.WithCollections IE.S IE.M Restarting.AllEnabledFeatures
    IE.SL IE.ML.
  Module OrdinaryReaderWakeups := FixedLaws.WithCollections IE.S IE.M
    Restarting.ReaderWakeupsOnlyFeatures IE.SL IE.ML.
  Definition ordinary_fixed := Ordinary.successful_run_fixed eq_refl.

