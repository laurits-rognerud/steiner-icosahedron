module

public import Steiner.Constants

public section

namespace Steiner

/-- Page 7 equation (10). The factors Q and U are the volume and
    the sum of p times the face charges. -/
theorem upper (ε Q U y : ℝ)
    (he : 0 ≤ ε) (hy : 0 ≤ y) (hy' : y ≤ 0.0908)
    (hvol : Q ≤ V₀*(1+ε)*(1-y)^3)
    (hcharge : U ≤ μ₀ * Real.sqrt (1+ε) * (1-y)^2) :
    Q+U ≤ V₀+μ₀ - (3*V₀+2*μ₀)*y + 17/10*y + ε*(V₀+μ₀/2) := by
  have hv := V_bounds.1
  have hm := price_bounds.1
  have hs : Real.sqrt (1+ε) ≤ 1 + ε/2 := by
    nlinarith [Real.sq_sqrt (show 0 ≤ 1+ε by linarith), sq_nonneg ε]
  have hw : 0 ≤ 1-y := by linarith
  have h1 : (1-y)^3 ≤ 1 := by
    simpa using pow_le_pow_left₀ hw (show 1-y ≤ 1 by linarith) 3
  have h2 : (1-y)^2 ≤ 1 := by
    simpa using pow_le_pow_left₀ hw (show 1-y ≤ 1 by linarith) 2
  have h3 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hv he)
  have h4 := mul_le_mul_of_nonneg_left h2 (mul_nonneg hm he)
  have h5 := mul_le_mul_of_nonneg_left hs (mul_nonneg hm (sq_nonneg (1-y)))
  have h6 := mul_le_mul_of_nonneg_left (curvature_bound y hy').le hy
  linarith only [hvol, hcharge, h3, h4, h5, h6]

variable {ι : Type*} [Fintype ι]

/-- Assemble the final sum without assuming any numerical constant checks.
    This is conditional on the geometric estimates, the per-face inequalities
    and their counting hypotheses. -/
theorem close (ε Q : ℝ) (a f t u g allowance : ι → ℝ)
    (ha : ∑ i, a i = 1) (ha' : ∀ i, 0 ≤ a i)
    (ht : ∀ i, t i = 1 - 14/5 * (a i - 1/20) - f i)
    (hf : ∀ i, f i ∈ Set.Icc (0:ℝ) (3/50))
    (hk : 0 ≤ missing ι)
    (he : 0 ≤ ε) (he' : ε ≤ 3/800 * missing ι)
    (hvariance : variance a < 11/1000)
    (hradial : ball ≤ Q + ∑ i, g i)
    (hvol : Q ≤ V₀*(1+ε)*(1-eta a f)^3)
    (hcharge : ∑ i, u i ≤ μ₀ * Real.sqrt (1+ε) * (1-eta a f)^2)
    (hallow : ∀ i, 0 ≤ allowance i)
    (hcount : ∑ i, allowance i ≤ 3/100 * missing ι)
    (hface : ∀ i, phi V₀ μ₀ ball (a i) (f i) (t i) (u i) (g i) ≤ allowance i) :
    Fintype.card ι = 20 ∧ ball = Q + ∑ i, g i ∧
    ∀ i, allowance i = 0 ∧ phi V₀ μ₀ ball (a i) (f i) (t i) (u i) (g i) = 0 := by
  have hv : 0 ≤ variance a :=
    add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (div_nonneg hk (by norm_num))
  have hη : 0 ≤ eta a f :=
    add_nonneg (mul_nonneg (by norm_num) hv)
      (Finset.sum_nonneg fun i _ => mul_nonneg (ha' i) (hf i).1)
  have hη' : eta a f ≤ 0.0908 := by
    have hsum : ∑ i, a i*f i ≤ ∑ i, a i*(3/50) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hf i).2 (ha' i)
    rw [← Finset.sum_mul, ha] at hsum
    unfold eta
    linarith only [hvariance, hsum]
  exact force_equality V₀ μ₀ ball ε Q a f t u g allowance ha ht hk
    (by linarith only [V_bounds.1, price_bounds.1]) he'
    (by linarith only [missing_facet_gap]) hradial
    (upper ε Q _ _ he hη hη' hvol hcharge) hallow hcount hface

end Steiner
