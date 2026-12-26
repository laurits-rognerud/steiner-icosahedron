module

public import Steiner.Reduction
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Tactic.GCongr

@[expose] public section

/-! Strict numerical comparisons used in the argument. Exact rational bounds only. -/
namespace Steiner

noncomputable def r : ℝ := (3 - Real.sqrt 5)/2
noncomputable def R : ℝ := Real.sqrt (1 + 4*r^2)
noncomputable def V₀ : ℝ := 20 * Real.sqrt 3 * r^2
noncomputable def μ₀ : ℝ := 2*r*V₀
noncomputable def ball : ℝ := 4*Real.pi*R^3/3
noncomputable def c : ℝ := 1080*Real.sqrt 3/(7+3*Real.sqrt 5)

private theorem root5 :
    2.23606797 < Real.sqrt 5 ∧ Real.sqrt 5 < 2.23606798 := by
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)
  have hn := Real.sqrt_nonneg (5:ℝ)
  constructor <;> nlinarith

theorem r_bounds : 0.38196601 < r ∧ r < 0.381966015 := by
  unfold r
  constructor <;> linarith [root5.1, root5.2]

theorem r_eq : r^2 = 3*r-1 := by
  unfold r
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)]

theorem scale_eq : 27 * V₀ = c := by
  unfold c V₀ r
  rw [eq_div_iff (by positivity)]
  have h : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  linear_combination 405 * Real.sqrt 3 * Real.sqrt 5 * h - 1485 * Real.sqrt 3 * h

/-- μ₀ is pM after the common factor Z is canceled. -/
theorem price_eq : 120 * Real.sqrt 3 * r^4 / (1+r^2) = μ₀ := by
  unfold μ₀ V₀
  rw [div_eq_iff (by positivity), show 1+r^2 = 3*r by linarith [r_eq]]
  ring

theorem V_bounds : 0 ≤ V₀ ∧ V₀ < 5.054057 := by
  have hs3 : Real.sqrt 3 < 1.73205081 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]
  have hr : 0 ≤ r := by linarith [r_bounds.1]
  unfold V₀
  constructor
  · positivity
  · calc
      _ ≤ 20 * (1.73205081 : ℝ) * 0.381966015^2 := by
        gcongr
        · exact r_bounds.2.le
      _ < _ := by norm_num

theorem price_bounds : 0 ≤ μ₀ ∧ μ₀ < 3.860957 := by
  have hr : 0 ≤ r := by linarith [r_bounds.1]
  have hv := V_bounds.1
  unfold μ₀
  constructor
  · positivity
  · calc
      _ ≤ 2*(0.381966015 : ℝ)*5.054057 := by
        gcongr
        · exact r_bounds.2.le
        · exact V_bounds.2.le
      _ < _ := by norm_num

theorem ball_lower : 8.347442 < ball := by
  have hr : 1.2584085 < R := by
    unfold R
    nlinarith [r_bounds.1, Real.sqrt_nonneg (1+4*r^2),
      Real.sq_sqrt (show (0:ℝ) ≤ 1+4*r^2 by positivity)]
  unfold ball
  calc
    _ < 4*(3.141592 : ℝ)*1.2584085^3/3 := by norm_num
    _ ≤ _ := by
      gcongr
      · exact Real.pi_gt_d6.le

theorem missing_facet_gap :
    3/800 * (V₀+μ₀/2) + 3/100 + 1/20000 < penalty V₀ μ₀ ball := by
  unfold penalty
  linarith only [V_bounds.2, price_bounds.2, ball_lower]

theorem curvature_bound (y : ℝ) (hy' : y ≤ 0.0908) :
    y * (3*V₀ + μ₀ - V₀*y) < 17/10 := by
  have hv := V_bounds.1
  have hm := price_bounds.1
  have aux : 0 ≤ 3*V₀ + μ₀ - V₀*(y+0.0908) := by
    nlinarith only [hv, hm, mul_le_mul_of_nonneg_left hy' hv]
  have step := mul_nonneg (sub_nonneg.mpr hy') aux
  linarith only [step, V_bounds.2, price_bounds.2]

end Steiner
