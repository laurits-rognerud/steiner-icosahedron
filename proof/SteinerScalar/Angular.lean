module

public import SteinerScalar.Row

@[expose] public section

open Set Filter MeasureTheory SteinerVolume SteinerSection SteinerRadial
open scoped Topology InnerProductSpace Pointwise Classical
noncomputable section
namespace SteinerScalar
open Steiner SteinerSpread SteinerCount

variable {t x b : ℝ}

def rad (t x : ℝ) := Real.sqrt (t^2 + 4*x^2)
def angleTerm (t x : ℝ) :=
  2*R^3 * (Real.pi/3 - Real.arctan (Real.sqrt 3 * t / rad t x))

theorem rad_pos (ht : 0 < t) (x : ℝ) : 0 < rad t x := by unfold rad; positivity

theorem rad_sq (t x : ℝ) : rad t x ^ 2 = t^2+4*x^2 := Real.sq_sqrt (by positivity)

theorem rad_deriv (ht : 0 < t) (x : ℝ) : HasDerivAt (rad t) (4*x/rad t x) x := by
  have h := ((((hasDerivAt_id' x).fun_pow 2).const_mul 4).const_add (t^2)).sqrt
    (by dsimp; positivity)
  convert h using 1
  · rfl
  · unfold rad; ring

theorem angle_deriv (ht : 0 < t) (x : ℝ) :
    HasDerivAt (angleTerm t) (2*Real.sqrt 3*R^3*t*x/((t^2+x^2)*rad t x)) x := by
  have hr := rad_pos ht x
  have hd := ((hasDerivAt_const x (Real.sqrt 3*t)).div (rad_deriv ht x) hr.ne').arctan
  have hh := (hd.const_sub (Real.pi/3)).const_mul (2*R^3)
  convert hh using 1
  · rfl
  · dsimp
    have he : 1+(Real.sqrt 3*t/rad t x)^2 = 4*(t^2+x^2)/(rad t x)^2 := by
      rw [div_pow,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
      field_simp
      linarith only [rad_sq t x]
    rw [he]
    field_simp
    ring

def cornerError (t u x : ℝ) :=
  t/(8*R^2*Real.sqrt 3*u^2)*cut (4*x^2-u^2)^3

def rowError (t u x : ℝ) :=
  3*t/(2*R^2)*(2*x/(Real.sqrt 3*u^2))*cut (4*x^2-u^2)^2

theorem error_deriv (t u x : ℝ) :
    HasDerivAt (cornerError t u) (rowError t u x) x := by
  have h := (cut_deriv (4*x^2-u^2) 2 (by decide)).comp x
    ((((hasDerivAt_id' x).fun_pow 2).const_mul 4).sub_const (u^2))
  convert h.const_mul (t/(8*R^2*Real.sqrt 3*u^2)) using 1
  · rfl
  · unfold rowError
    norm_num
    ring

def major (t u x : ℝ) := angleTerm t x - Real.sqrt 3*t*x^2 + cornerError t u x

def majorSlope (t u x : ℝ) :=
  2*t*(Real.sqrt 3*x)*(R^3/((t^2+x^2)*rad t x)-1) + rowError t u x

theorem major_deriv (ht : 0 < t) (u x : ℝ) :
    HasDerivAt (major t u) (majorSlope t u x) x := by
  have h := (angle_deriv ht x).sub (((hasDerivAt_id' x).fun_pow 2).const_mul (Real.sqrt 3*t))
  convert h.add (error_deriv t u x) using 1
  · rfl
  · unfold majorSlope
    ring

theorem major_zero (ht : 0 < t) (u : ℝ) : major t u 0 = 0 := by
  have hr : rad t 0 = t := by simp [rad,Real.sqrt_sq ht.le]
  have he : cut (4*(0:ℝ)^2-u^2) = 0 := max_eq_right (by nlinarith only [sq_nonneg u])
  rw [major,cornerError,angleTerm,hr,he,mul_div_cancel_right₀ _ ht.ne',Real.arctan_sqrt_three]
  ring

end SteinerScalar

