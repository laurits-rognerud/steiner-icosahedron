module

public import SteinerScalar.Comparison

@[expose] public section

open Set Filter MeasureTheory SteinerVolume SteinerSection SteinerRadial
open scoped Topology InnerProductSpace Pointwise Classical
noncomputable section
namespace SteinerScalar
open Steiner SteinerSpread SteinerCount

variable {x b a t : ℝ}

theorem y_range (ht : 311/450 < t) (hu : t ≤ 114/100) : 1/2 < Y R t ∧ Y R t < 11/10 := by
  have hr : R^2 = 1 + 4*r^2 := Real.sq_sqrt (by positivity)
  have hR := R_range.2
  have ha : 0 < t := by linarith only [ht]
  have hR' : t < R := hu.trans_lt R_range.1
  have hq : 0 ≤ R^2-t^2 := sub_nonneg.mpr (by gcongr)
  have hy : Y R t ^ 2 = R^2-t^2 := Real.sq_sqrt hq
  have ht2 : (311/450:ℝ)^2 < t^2 := by gcongr
  have hu2 : t^2 ≤ (114/100:ℝ)^2 := by gcongr
  have hR2 : R^2 < (63/50:ℝ)^2 := (sq_lt_sq₀ R_pos.le (by norm_num)).mpr hR
  have hr2 : (0.3819:ℝ)^2 ≤ r^2 := by
    have hl : 0.3819 ≤ r := by linarith only [r_bounds.1]
    gcongr
  have hn : 0 ≤ Y R t := Real.sqrt_nonneg _
  constructor
  · nlinarith only [hy,hr,hr2,hu2,hn]
  · nlinarith only [hy,hR2,ht2]

/-- Reduce the comparison disk to its positive part in units of the
input radius. The clamp defining the discount is unchanged. -/
def clip (a t b : ℝ) := min (Y R t / a) b

theorem clipped (ht : 311/450 < t) (hu : t ≤ 114/100) (hb : 0 ≤ b)
    (ha : 1 ≤ a) (ha' : a ≤ 2) :
    0 ≤ clip a t b ∧ clip a t b ≤ b ∧ clip a t b < 11/10 ∧
    a * clip a t b ≤ Y R t ∧ discount (clip a t b) = discount b ∧
    diskG R t (a*b) = diskG R t (a * clip a t b) := by
  obtain ⟨hl,hh⟩ := y_range ht hu
  have hap : 0 < a := by linarith only [ha]
  have he : 1/4 ≤ Y R t / a := (le_div_iff₀ hap).mpr (by linarith only [hl,ha'])
  have hf : Y R t / a < 11/10 := (div_lt_iff₀ hap).mpr (by linarith only [hh,ha])
  have hm : a * clip a t b = min (Y R t) (a*b) := by
    rw [clip,mul_min_of_nonneg _ _ hap.le,mul_div_cancel₀ _ hap.ne']
  refine ⟨le_min ((by norm_num : (0:ℝ) ≤ 1/4).trans he) hb,min_le_right _ _,
    lt_of_le_of_lt (min_le_left _ _) hf,by rw [hm]; exact min_le_left _ _,?_,?_⟩
  · rcases le_total b (Y R t / a) with h|h
    · rw [clip,min_eq_right h]
    · rw [clip,min_eq_left h,discount_high he,discount_high (he.trans h)]
  · rw [hm,disk_clip R_pos.le (show 0 < t by linarith only [ht])]

theorem top_clearance {v : ℝ}
    (hh : (distFor x 0)^2 + 1.654*v^2 ≤ 1.583) :
    v ≤ Y R (distFor x 0) / ratio := by
  have hr : R^2 = 1+4*r^2 := Real.sq_sqrt (by positivity)
  have hl : 1.583 ≤ R^2 := by nlinarith only [hr,r_bounds.1]
  apply (le_div_iff₀ ratio_pos).mpr
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow]
  linarith only [hl,hh,mul_le_mul_of_nonneg_left ratio_sq (sq_nonneg v)]

end SteinerScalar

