module

public import SteinerRadial.Slices

public section

open Set Filter MeasureTheory SteinerVolume
open scoped Topology InnerProductSpace Pointwise Classical
noncomputable section
namespace SteinerRadial

variable {t H : ℝ} {D : Set F}

/-- The exact volume swept out by an arbitrary compact planar section.
The area factor is proved by two-dimensional dilation on each horizontal slice. -/
theorem sector_volume (n : E) (hH : 0 ≤ H) (ht : 0 < t) (hc : IsCompact D) :
    volume.real (sector n H t D) = flux H t D := by
  have hk := (rays_compact H ht hc).image (stretch_cont t)
  have hm := (sector_compact n H ht hc).measurableSet
  have hi : Function.Injective (SteinerVolume.join n) :=
    (show Function.LeftInverse (SteinerVolume.split n) (SteinerVolume.join n) from split_join n).injective
  have hfi : Integrable ((stretch t '' rays H t D).indicator (1 : ℝ × F → ℝ))
      (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (integrable_indicator_iff hk.measurableSet).mpr (integrableOn_const hk.measure_lt_top.ne)
  rw [← (join_preserving n).measureReal_preimage hm.nullMeasurableSet,sector,
    preimage_image_eq _ hi,← integral_indicator_one hk.measurableSet,Measure.volume_eq_prod,
    integral_prod _ hfi]
  simp_rw [horizontal H ht hc]
  rw [← integral_prod _ (density_integrable H ht hc),integral_prod_symm _ (density_integrable H ht hc)]
  simp_rw [vertical hH ht D]
  exact integral_indicator hc.measurableSet

end SteinerRadial

