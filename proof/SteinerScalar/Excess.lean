module

public import SteinerScalar.Angular

public section

open Set Filter MeasureTheory SteinerVolume SteinerSection SteinerRadial
open scoped Topology InnerProductSpace Pointwise Classical
noncomputable section
namespace SteinerScalar
open Steiner SteinerSpread SteinerCount

variable {t b x : ℝ}

theorem strip_major (ht : 0 < t) (hR : t < R) (hx : 0 ≤ x) (hx' : x ≤ Y R t) :
    3 * strip t x ≤ majorSlope t (Y R t) x := by
  let u := Y R t
  let v := Real.sqrt (u^2-x^2)
  have ha : 0 < R^2-t^2 := sub_pos.mpr ((sq_lt_sq₀ ht.le R_pos.le).mpr hR)
  have hu : 0 < u := Real.sqrt_pos.mpr ha
  have hu2 : u^2 = R^2-t^2 := Real.sq_sqrt ha.le
  have hv : 0 ≤ v := Real.sqrt_nonneg _
  have he : v^2 = u^2-x^2 := Real.sq_sqrt (sub_nonneg.mpr (pow_le_pow_left₀ hx hx' 2))
  have hq : t^2+x^2 + (Real.sqrt 3*x)^2 = t^2+4*x^2 := by
    rw [mul_pow,Real.sq_sqrt (by norm_num)]; ring
  have h := strip_upper ht hx hv (by linarith only [he,hu2])
  rw [primitive_diff _ _ (by positivity) hv,hq] at h
  have hr := R_pos
  refine h.trans (add_le_add le_rfl ?_)
  unfold rowError
  change _ ≤ 3*t/(2*R^2)*(2*x/(Real.sqrt 3*u^2))*cut (4*x^2-u^2)^2
  linarith only [mul_le_mul_of_nonneg_left (corner_loss hx hu hx' hv he)
    (by positivity : 0 ≤ 3*t/(2*R^2))]

/-- The cubic error is zero exactly where the untruncated kernel
already suffices, including at the regular corner. -/
theorem triangle_major (ht : 0 < t) (hR : t < R) (hb : 0 ≤ b) (hY : b ≤ Y R t) :
    triangleG R t b ≤ major t (Y R t) b := by
  obtain ⟨he,hi⟩ := wedge_integral ht hb
  have hc : Continuous (major t (Y R t)) :=
    continuous_iff_continuousAt.mpr fun x => (major_deriv ht _ x).continuousAt
  have hm := intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le hb hc.continuousOn
    (fun x _ => (major_deriv ht _ x).hasDerivWithinAt)
    (hi.const_mul 3) (fun x hx => strip_major ht hR hx.1.le (hx.2.le.trans hY))
  rw [intervalIntegral.integral_const_mul,major_zero ht,sub_zero] at hm
  rw [← he] at hm
  exact (three_wedges ht b).trans hm

theorem angle_ratio (ht : 0 < t) (b : ℝ) : angleTerm t b = angleTerm 1 (b/t) := by
  have h : rad 1 (b/t) = rad t b / t := by
    apply (sq_eq_sq₀ (rad_pos one_pos _).le (div_pos (rad_pos ht _) ht).le).mp
    rw [rad_sq,div_pow (rad t b),rad_sq]
    field_simp
  rw [angleTerm,angleTerm,h,div_div_eq_mul_div,mul_one]

end SteinerScalar

