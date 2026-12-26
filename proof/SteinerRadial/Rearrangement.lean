module

public import SteinerRadial.Disk

public section

open Set Filter MeasureTheory SteinerVolume
open scoped Topology InnerProductSpace Pointwise Classical
noncomputable section
namespace SteinerRadial

variable {H t b : ℝ} {D : Set F}

/-- Comparison with a disk of any radius. Its boundary weight is an
explicit multiplier for the difference of planar areas. -/
theorem disk_comparison (hH : 0 ≤ H) (ht : 0 < t) (hb : 0 ≤ b)
    (hm : MeasurableSet D) (hf : volume D ≠ ⊤) :
    flux H t D + volume.real (disk b) * profile H t b ≤
      diskG H t b + volume.real D * profile H t b := by
  let k := profile H t b
  let C := fun _ : F => k
  have hm' := (disk_compact b).measurableSet
  have hp : D.indicator (J H t) + (disk b).indicator C ≤
      (disk b).indicator (J H t) + D.indicator C := by
    intro y
    simp only [Pi.add_apply]
    by_cases hy : y ∈ disk b
    · rw [indicator_of_mem hy,indicator_of_mem hy]
      by_cases h : y ∈ D
      · rw [indicator_of_mem h,indicator_of_mem h]
      · rw [indicator_of_notMem h,indicator_of_notMem h,zero_add,add_zero]
        exact profile_anti hH ht (norm_nonneg _) (disk_mem.mp hy)
    · rw [indicator_of_notMem hy,indicator_of_notMem hy,add_zero,zero_add]
      by_cases h : y ∈ D
      · rw [indicator_of_mem h,indicator_of_mem h]
        exact profile_anti hH ht hb (le_of_not_ge (fun h => hy (disk_mem.mpr h)))
      · rw [indicator_of_notMem h,indicator_of_notMem h]
  have hi := integrable_J hH ht
  have hA : Integrable (D.indicator C) := (integrable_indicator_iff hm).mpr
    (integrableOn_const hf)
  have hB : Integrable ((disk b).indicator C) := (integrable_indicator_iff hm').mpr
    (integrableOn_const (disk_compact b).measure_lt_top.ne)
  have h := integral_mono ((hi.indicator hm).add hB) ((hi.indicator hm').add hA) hp
  simp only [Pi.add_apply] at h
  rw [integral_add (hi.indicator hm) hB,integral_add (hi.indicator hm') hA,
    integral_indicator (f := J H t) hm,integral_indicator (f := J H t) hm',
    integral_indicator hm',integral_indicator hm,show C = (fun _ : F => k) from rfl,
    setIntegral_const,setIntegral_const,smul_eq_mul,smul_eq_mul] at h
  exact h

/-- Among all measurable sets of area at most πb² the centered disk maximizes the integral. -/
theorem disk_max (hH : 0 ≤ H) (ht : 0 < t) (hb : 0 ≤ b) (hm : MeasurableSet D)
    (hf : volume D ≠ ⊤) (ha : volume.real D ≤ Real.pi * b^2) :
    flux H t D ≤ diskG H t b := by
  rw [← disk_area hb] at ha
  have h := disk_comparison hH ht hb hm hf
  linarith only [h,mul_le_mul_of_nonneg_right ha (profile_nonneg H ht b)]

end SteinerRadial

