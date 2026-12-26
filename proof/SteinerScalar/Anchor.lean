module

public import SteinerScalar.Excess

@[expose] public section

open Set Filter MeasureTheory SteinerVolume SteinerSection SteinerRadial
open scoped Topology InnerProductSpace Pointwise Classical
noncomputable section
namespace SteinerScalar
open Steiner SteinerSpread SteinerCount

theorem regular_arctan : Real.arctan (Real.sqrt 3/R) = 3*Real.pi/10 := by
  have hp := Real.pi_pos
  have hc : Real.cos (3*Real.pi/10) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith,by linarith⟩).ne'
  have h1 : Real.sin (3*Real.pi/10) = 1 - r/2 := by
    rw [show 3*Real.pi/10 = Real.pi/2-Real.pi/5 by ring, Real.sin_pi_div_two_sub,
      Real.cos_pi_div_five,r]
    ring
  have h2 : (1-r/2)^2 = 3/4-r/4 := by linarith only [r_eq]
  have h3 : Real.cos (3*Real.pi/10)^2 = 1/4+r/4 := by
    have hs := Real.sin_sq_add_cos_sq (3*Real.pi/10)
    rw [h1,h2] at hs
    linarith
  have h4 : R^2 = 12*r-3 := by
    have he : R^2 = 1+4*r^2 := Real.sq_sqrt (by positivity)
    linarith only [he,r_eq]
  have h5 : Real.sqrt 3/R = Real.tan (3*Real.pi/10) := by
    apply (sq_eq_sq₀ (div_nonneg (Real.sqrt_nonneg _) R_pos.le)
      (Real.tan_pos_of_pos_of_lt_pi_div_two (by linarith) (by linarith)).le).mp
    rw [Real.tan_eq_sin_div_cos,div_pow,div_pow,Real.sq_sqrt (by norm_num),h1,h2]
    rw [div_eq_div_iff (pow_ne_zero 2 R_pos.ne') (pow_ne_zero 2 hc),h3,h4]
    linarith only [r_eq]
  rw [h5,Real.arctan_tan (by linarith) (by linarith)]

theorem regular_angle : angleTerm 1 r = ball/20 := by
  have h : rad 1 r = R := by simp [rad,R]
  rw [angleTerm,h,mul_one,regular_arctan,ball]
  ring

def tangentPrice := Real.sqrt 3 * (2*r + 2*r^2)

def cubic (w : ℝ) := ball/20 + tangentPrice*(w-r) + 1.05*(w-r)^2 - 2*(w-r)^3
def slope (w : ℝ) := tangentPrice + (w-r)*(2.1-6*(w-r))

theorem cubic_deriv (w : ℝ) : HasDerivAt cubic (slope w) w := by
  have h := (hasDerivAt_id' w).sub_const r
  have h1 := (h.const_mul tangentPrice).const_add (ball/20)
  convert (h1.add ((h.fun_pow 2).const_mul 1.05)).sub ((h.fun_pow 3).const_mul 2) using 1
  · rfl
  · unfold slope; ring

theorem tangent_price_identity :
    tangentPrice * ((1+r^2)*R) = 2*Real.sqrt 3*R^3*r := by
  have he : R^2 = 1+4*r^2 := Real.sq_sqrt (by positivity)
  have hc : (2*r+2*r^2)*(1+r^2) = 2*R^2*r := by
    linear_combination 2*r^2*r_eq - 2*r*he
  unfold tangentPrice
  linear_combination Real.sqrt 3 * R * hc

theorem price_identity : price * triangleZ = 2 * Real.sqrt 3 * r^2 := by
  have hr : 0 < r := by linarith only [r_bounds.1]
  have hz := triangleZ_pos
  rw [price,show 1+r^2 = 3*r by linarith only [r_eq]]
  field_simp
  ring

end SteinerScalar

