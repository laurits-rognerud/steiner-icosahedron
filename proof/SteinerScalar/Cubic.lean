module

public import SteinerScalar.Slope
public import SteinerScalar.Checks

@[expose] public section

open Set Filter MeasureTheory SteinerVolume SteinerSection SteinerRadial
open scoped Topology InnerProductSpace Pointwise Classical
noncomputable section
namespace SteinerScalar
open Steiner SteinerSpread SteinerCount

variable {w : ℝ}

def excessSlope (w : ℝ) :=
  slope w - 2*Real.sqrt 3*R^3*1*w/((1^2+w^2)*rad 1 w)

theorem slope_sign (hl : 1/4 ≤ w) (hu : w ≤ 17/25) :
    (w < r → excessSlope w < 0) ∧ (r < w → 0 < excessSlope w) := by
  obtain ⟨hs,ht⟩ := angle_grid_sound
    (show enc ⟨250000000,680000000⟩ w by
      unfold enc; norm_num; constructor <;> linarith only [hl,hu]) angle_verified
  have hr := R_pos
  have hp : 0 < w := by linarith
  have hd := rad_pos (show (0:ℝ) < 1 by norm_num) w
  have he := slope_factor w
  have hq : 0 < (1+w^2)*rad 1 w := by positivity
  have hc := sq_lt_sq₀ (mul_pos hs hq).le
    (show 0 ≤ 2*Real.sqrt 3*R^3*1*w by positivity)
  unfold excessSlope
  rw [one_pow]
  constructor
  · intro h
    apply sub_neg.mpr
    apply (lt_div_iff₀ hq).mpr
    apply hc.mp
    linarith only [he,mul_neg_of_neg_of_pos (sub_neg.mpr h) ht]
  · intro h
    apply sub_pos.mpr
    apply (div_lt_iff₀ hq).mpr
    apply (sq_lt_sq₀ (by positivity) (mul_pos hs hq).le).mp
    linarith only [he,mul_pos (sub_pos.mpr h) ht]

/-- The cubic touches the angular part at r. Both value and first-order
cancellation use the exact constants. -/
theorem angular_upper (hl : 1/4 ≤ w) (hu : w ≤ 17/25) :
    angleTerm 1 w ≤ cubic w := by
  let f : ℝ → ℝ := fun z => cubic z - angleTerm 1 z
  have hd (z : ℝ) : HasDerivAt f (excessSlope z) z :=
    (cubic_deriv z).sub (angle_deriv one_pos z)
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun z => (hd z).continuousAt
  have he : f r = 0 := by simp [f,cubic,regular_angle]
  suffices h : 0 ≤ f w from sub_nonneg.mp h
  rcases lt_trichotomy w r with h|h|h
  · obtain ⟨z,hz,hz'⟩ := exists_hasDerivAt_eq_slope f excessSlope h hc.continuousOn
      (fun z _ => hd z)
    have hs := (slope_sign (hl.trans hz.1.le) (by linarith only [hz.2,r_bounds.2])).1 hz.2
    rw [hz'] at hs
    linarith only [he,(div_lt_iff₀ (sub_pos.mpr h)).mp hs]
  · rw [h,he]
  · obtain ⟨z,hz,hz'⟩ := exists_hasDerivAt_eq_slope f excessSlope h hc.continuousOn
      (fun z _ => hd z)
    have hs := (slope_sign (by linarith only [hz.1,r_bounds.1]) (hz.2.le.trans hu)).2 hz.1
    rw [hz'] at hs
    linarith only [he,(div_pos_iff_of_pos_right (sub_pos.mpr h)).mp hs]

end SteinerScalar

