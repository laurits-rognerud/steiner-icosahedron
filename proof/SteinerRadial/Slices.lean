module

public import SteinerRadial.RaySet
public import SteinerRadial.Vertical

@[expose] public section

open Set Filter MeasureTheory SteinerVolume
open scoped Topology InnerProductSpace Pointwise Classical
noncomputable section
namespace SteinerRadial

variable {t H : ℝ} {D : Set F}

/-- Factor from the two tangential coordinates. -/
theorem area_dilation (r : ℝ) (A : Set F) : volume.real (r • A) = r^2 * volume.real A := by
  rw [measureReal_def,Measure.addHaar_smul,ENNReal.toReal_mul,ENNReal.toReal_ofReal (abs_nonneg _)]
  simp [F,measureReal_def,abs_of_nonneg (sq_nonneg r)]

def density (H t : ℝ) (D : Set F) : ℝ × F → ℝ :=
  (rays H t D).indicator (fun p => (p.1/t)^2)

theorem density_integrable (H : ℝ) (ht : 0 < t) (hc : IsCompact D) :
    Integrable (density H t D) (volume.prod volume) := by
  have hk := rays_compact H ht hc
  rw [← Measure.volume_eq_prod]
  exact (integrable_indicator_iff hk.measurableSet).mpr
    ((show Continuous (fun p : ℝ × F => (p.1/t)^2) by fun_prop).continuousOn.integrableOn_compact hk)

/-- Integrate a horizontal slice of the stretched set using the original y-coordinates. -/
theorem horizontal (H : ℝ) (ht : 0 < t) (hc : IsCompact D) (s : ℝ) :
    (∫ z : F, (stretch t '' rays H t D).indicator (1 : ℝ × F → ℝ) (s,z)) =
      ∫ y : F, density H t D (s,y) := by
  have hk := rays_compact H ht hc
  have cm : Continuous fun z : F => (s,z) := by fun_prop
  have hm : MeasurableSet {z | (s,z) ∈ stretch t '' rays H t D} :=
    cm.measurable (hk.image (stretch_cont t)).measurableSet
  have hm' : MeasurableSet {y | (s,y) ∈ rays H t D} := cm.measurable hk.measurableSet
  have he : (fun y => density H t D (s,y)) =
      fun y => (s/t)^2 * {y | (s,y) ∈ rays H t D}.indicator (1 : F → ℝ) y := by
    funext y
    by_cases hy : (s,y) ∈ rays H t D <;> simp [density,hy]
  change (∫ z : F, {z | (s,z) ∈ stretch t '' rays H t D}.indicator (1 : F → ℝ) z) = _
  rw [integral_indicator_one hm,stretch_slice,area_dilation,he,integral_const_mul,
    integral_indicator_one hm']

/-- The other order of integration gives exactly the positive radial weight. -/
theorem vertical (hH : 0 ≤ H) (ht : 0 < t) (D : Set F) (y : F) :
    (∫ s : ℝ, density H t D (s,y)) = D.indicator (J H t) y := by
  by_cases hy : y ∈ D
  · have he : (fun s => density H t D (s,y)) =
        (Icc t (H*t/depth t y)).indicator (fun s => (s/t)^2) := by
      funext s
      simp only [density,indicator_apply,ray_interval H ht,hy,true_and]
    rw [he,integral_indicator measurableSet_Icc,radial_integral hH ht,indicator_of_mem hy]
  · have he : (fun s => density H t D (s,y)) = 0 := by
      funext s
      simp [density,ray_interval H ht,hy]
    rw [he,indicator_of_notMem hy]
    simp

end SteinerRadial

