module

public import SteinerRadial.RaySet

public section

open Set Filter MeasureTheory SteinerVolume
open scoped Topology InnerProductSpace Pointwise Classical
noncomputable section
namespace SteinerRadial

variable {n x : E} {t H : ℝ} {D : Set F}

theorem join_smul (n : E) (t r : ℝ) (y : F) :
    SteinerVolume.join n (r*t,r • y) = r • SteinerVolume.join n (t,y) := by
  unfold SteinerVolume.join
  rw [← map_smul]
  rfl

theorem in_sector (ht : 0 < t) {y : F} (hy : y ∈ D) {r : ℝ} (hr : 1 ≤ r)
    (he : x = r • SteinerVolume.join n (t,y)) (hx : ‖x‖ ≤ H) : x ∈ sector n H t D := by
  have hr0 : 0 ≤ r := zero_le_one.trans hr
  rw [he,norm_smul,Real.norm_eq_abs,abs_of_nonneg hr0,norm_eq] at hx
  have hl : t ≤ r*t := le_mul_of_one_le_left ht.le hr
  have hu : r*t * depth t y ≤ H*t := by
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right hx ht.le
  refine ⟨stretch t (r*t,y),⟨(r*t,y),⟨hy,hl,hu⟩,rfl⟩,?_⟩
  rw [stretch,mul_div_cancel_right₀ _ ht.ne',join_smul,he]

/-- A sector consists of the points inside the ball lying at or beyond
a point of D on the same ray. No normal-length assumption is needed. -/
theorem sector_iff (ht : 0 < t) :
    x ∈ sector n H t D ↔ ‖x‖ ≤ H ∧
      ∃ y ∈ D, ∃ r : ℝ, 1 ≤ r ∧ x = r • SteinerVolume.join n (t,y) := by
  constructor
  · rintro ⟨_,⟨⟨s,y⟩,⟨hy,hl,hu⟩,rfl⟩,rfl⟩
    change t ≤ s at hl
    change s * depth t y ≤ H*t at hu
    have he : SteinerVolume.join n (stretch t (s,y)) = (s/t) • SteinerVolume.join n (t,y) := by
      rw [← join_smul,div_mul_cancel₀ _ ht.ne']
      rfl
    have hr := (one_le_div ht).mpr hl
    refine ⟨?_,y,hy,s/t,hr,he⟩
    rw [he,norm_smul,Real.norm_eq_abs,abs_of_nonneg (zero_le_one.trans hr),norm_eq,
      div_mul_eq_mul_div,div_le_iff₀ ht]
    exact hu
  · rintro ⟨hx,y,hy,r,hr,he⟩
    exact in_sector ht hy hr he hx

end SteinerRadial

