module

public import SteinerScalar.Line

public section

open Set Filter MeasureTheory SteinerVolume SteinerSection SteinerRadial
open scoped Topology InnerProductSpace Pointwise Classical
noncomputable section
namespace SteinerScalar
open Steiner SteinerSpread SteinerCount

open SteinerPilot
variable {x m t v u : ℝ}

theorem strip_upper (ht : 0 < t) (hx : 0 ≤ x) (hv : 0 ≤ v)
    (he : v^2 = R^2 - (t^2+x^2)) :
    3 * strip t x ≤
      primitive t (t^2+x^2) (Real.sqrt 3*x) v (Real.sqrt 3*x) -
      primitive t (t^2+x^2) (Real.sqrt 3*x) v (-(Real.sqrt 3*x)) := by
  let m := Real.sqrt 3*x
  have hm : 0 ≤ m := by unfold m; positivity
  have hq : 0 < t^2+x^2 := by positivity
  have hi : Continuous (fun y => 3 * rowJ t x y) := by
    unfold rowJ
    exact continuous_const.mul ((J_cont R ht).comp (point_cont.comp (continuous_const.prodMk continuous_id)))
  have hp : Continuous (primitive t (t^2+x^2) m v) :=
    continuous_iff_continuousAt.mpr fun y => (primitive_deriv t m v hq y).continuousAt
  rw [strip,← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le (neg_le_self hm)
    hp.continuousOn (fun y _ => (primitive_deriv t m v hq y).hasDerivWithinAt)
    (hi.integrableOn_Icc) (fun _ hy => row_bound ht hm hv he ⟨hy.1.le,hy.2.le⟩)

theorem primitive_diff (t q : ℝ) (hm : 0 ≤ m) (hv : 0 ≤ v) :
    primitive t q m v m - primitive t q m v (-m) =
      2*t*m*(R^3/(q*Real.sqrt (q+m^2))-1) +
      3*t/(2*R^2)*(m+v)*cut (m-v)^2 := by
  have hn : cut (-m-v) = 0 := max_eq_right (by linarith)
  rw [primitive,primitive,neg_neg,neg_sq,hn]
  ring

theorem corner_loss (hx : 0 ≤ x) (hu : 0 < u) (hxu : x ≤ u)
    (hv : 0 ≤ v) (he : v^2 = u^2-x^2) :
    (Real.sqrt 3*x+v)*cut (Real.sqrt 3*x-v)^2 ≤
      (2*x)/(Real.sqrt 3*u^2)*cut (4*x^2-u^2)^2 := by
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  rcases le_total (Real.sqrt 3*x) v with h|h
  · rw [show cut (Real.sqrt 3*x-v) = 0 from max_eq_right (sub_nonpos.mpr h)]
    simp only [zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,mul_zero]
    positivity
  have h1 := pow_le_pow_left₀ hv h 2
  rw [mul_pow,hs] at h1
  have hl : u ≤ 2*x := le_of_sq_le_sq (by linarith only [h1,he]) (by positivity)
  have h2 : Real.sqrt 3*(u-x) ≤ v := by
    apply le_of_sq_le_sq _ hv
    rw [mul_pow,hs]
    linarith only [he,mul_nonneg (sub_nonneg.mpr hxu) (sub_nonneg.mpr hl)]
  have hd : Real.sqrt 3*u^2 ≤ 2*x*(Real.sqrt 3*x+v) := by
    have h3 : Real.sqrt 3*u ≤ Real.sqrt 3*x+v := by linarith only [h2]
    linarith only [mul_le_mul hl h3 (by positivity) (by positivity)]
  rw [cut,cut,max_eq_left (sub_nonneg.mpr h),
    max_eq_left (by linarith only [h1,he] : 0 ≤ 4*x^2-u^2)]
  have h4 : 4*x^2-u^2 = (Real.sqrt 3*x+v)*(Real.sqrt 3*x-v) := by
    linarith only [he,congrArg (fun a => a*x^2) hs]
  rw [h4,mul_pow,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hd
    (show 0 ≤ (Real.sqrt 3*x+v)*(Real.sqrt 3*x-v)^2 by positivity)]

end SteinerScalar

