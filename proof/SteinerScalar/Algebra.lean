module

public import SteinerScalar.Bounds

public section

open Set Filter MeasureTheory SteinerVolume SteinerSection SteinerRadial
open scoped Topology InnerProductSpace Pointwise Classical
noncomputable section
namespace SteinerScalar
open Steiner SteinerSpread SteinerCount

variable {x b f t : ℝ}

theorem dist_eq (x f : ℝ) : distFor x f = 1 - 14/5 * (x^2 / 20 - 1/20) - f := by
  unfold distFor
  ring

theorem dist_range (hx : 0 ≤ x) (hu : x < 5/3) (hf : f ∈ Icc (0:ℝ) (3/50)) :
    311/450 < distFor x f ∧ distFor x f ≤ 114/100 := by
  have hs : x^2 < (5/3:ℝ)^2 := by gcongr
  unfold distFor
  constructor
  · linarith only [hs,hf.2]
  · linarith only [sq_nonneg x,hf.1]

theorem dist_legal (hx : 0 ≤ x) (hu : x < 5/3) (hf : f ∈ Icc (0:ℝ) (3/50)) :
    0 < distFor x f ∧ distFor x f < R := by
  obtain ⟨hl,hr⟩ := dist_range hx hu hf
  exact ⟨lt_trans (by norm_num) hl,hr.trans_lt R_range.1⟩

theorem correction_upper (x : ℝ) (hf : 0 ≤ f) (u g : ℝ) :
    phi V₀ μ₀ ball (x^2/20) f (distFor x f) u g ≤ g - u + correction x f := by
  let D := 3*V₀+2*μ₀
  have h1 : (V₀-ball)/20+μ₀/40+0.0119 ≤ -0.0562 := by
    linarith only [V_bounds.2,ball_lower,price_bounds.2]
  have h2 : (0.14*D+μ₀/2-0.476)/20 ≤ 0.233 := by
    unfold D
    linarith only [V_bounds.2,price_bounds.2]
  have h3 : 0.1482 ≤ 0.007*(D-1.7) := by
    unfold D
    linarith only [V_lower,mu_lower]
  have h4 : 1.059 ≤ (D-1.7)/20 := by
    unfold D
    linarith only [V_lower,mu_lower]
  have h2' := mul_le_mul_of_nonneg_right h2 (sq_nonneg x)
  have h3' := mul_le_mul_of_nonneg_right h3 (show 0 ≤ x^4 by positivity)
  have h4' := mul_le_mul_of_nonneg_right h4 (mul_nonneg hf (sq_nonneg x))
  unfold phi distFor correction
  unfold D at h2' h3' h4'
  linarith only [h1,h2',h3',h4']

/-- The positive polynomial gives a strict upper bound even if the
quantity to be compared with a square root happens to be negative. -/
theorem radical_step {q k p w : ℝ} (ht : 0 < distFor x f) (hq : 0 ≤ q)
    (hg : 0 < gap q k p w x b f) :
    4.174 * (1 - distFor x f / Real.sqrt ((distFor x f)^2 + q*b^2)) -
      distFor x f * b * (k*b+p*x) + correction x f < w := by
  let t := distFor x f
  have hs : 0 < t^2+q*b^2 := add_pos_of_pos_of_nonneg (pow_pos ht 2)
    (mul_nonneg hq (sq_nonneg b))
  have hh : (lhs k p w x b f * Real.sqrt (t^2+q*b^2))^2 < (4.174*t)^2 := by
    rw [mul_pow,Real.sq_sqrt hs.le]
    exact sub_pos.mp hg
  have h1 : lhs k p w x b f * Real.sqrt (t^2+q*b^2) < 4.174*t := by
    by_contra! h
    exact (not_le.mpr hh) (pow_le_pow_left₀ (mul_nonneg (by norm_num) ht.le) h 2)
  have h2 := (lt_div_iff₀ (Real.sqrt_pos.mpr hs)).mpr h1
  rw [mul_div_assoc] at h2
  unfold lhs at h2
  dsimp only [t] at h2
  linarith only [h2]

end SteinerScalar

