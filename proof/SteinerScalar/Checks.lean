module

public import SteinerScalar.Verify

public section

open Set Filter MeasureTheory SteinerVolume SteinerSection SteinerRadial
open scoped Topology InnerProductSpace Pointwise Classical
noncomputable section
namespace SteinerScalar
open Steiner SteinerSpread SteinerCount

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 6000 in
theorem angle_verified : angleGrid 8 ⟨250000000,680000000⟩ = true := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 6000 in
theorem region_verified : gridCheck 12 ⟨800000000,1340000000⟩ ⟨270000000,600000000⟩ = true := by decide +kernel

end SteinerScalar

