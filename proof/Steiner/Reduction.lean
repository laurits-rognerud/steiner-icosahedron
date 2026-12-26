module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
Page 7 of Steiner-Twelve. The theorem is conditional. Its inputs are the
geometric and analytic inequalities, not a proof that every polytope has them.
μ stands for p*M. The quantity u i includes p, so u i = p*t_i*x_i*Z_i*b_i.
-/
namespace Steiner
open Finset

variable {ι : Type*} [Fintype ι]

/-- Zero facets are used in the variance only, never in the radial integral. -/
noncomputable def missing (ι : Type*) [Fintype ι] : ℝ := 20 - (Fintype.card ι : ℝ)

noncomputable def variance (a : ι → ℝ) : ℝ :=
  (∑ i, (a i - 1/20)^2) + missing ι / 400

noncomputable def eta (a f : ι → ℝ) : ℝ :=
  14/5 * variance a + ∑ i, a i * f i

noncomputable def phi (V μ B a f t u g : ℝ) : ℝ :=
  g - u + (3*V + 2*μ) * (a*(t-1)) - (B-V-μ)/20 +
    μ/2 * (a-1/20) + 17/10 * (14/5 * (a-1/20)^2 + a*f)

noncomputable def penalty (V μ B : ℝ) : ℝ :=
  (B-V-μ)/20 + μ/40 - (17/10)*(14/5)/400

theorem deviation_sum (a : ι → ℝ) (ha : ∑ i, a i = 1) :
    ∑ i, (a i - 1/20) = missing ι / 20 := by
  rw [sum_sub_distrib, ha, sum_const, card_univ, nsmul_eq_mul]
  unfold missing
  ring

theorem offset_sum (a f t : ι → ℝ) (ha : ∑ i, a i = 1)
    (ht : ∀ i, t i = 1 - 14/5 * (a i - 1/20) - f i) :
    ∑ i, a i * (t i - 1) = -eta a f := by
  have h : ∀ i, a i * (t i - 1) =
      -(14/5 * (a i - 1/20)^2 + 14/100 * (a i - 1/20) + a i*f i) := by
    intro i
    rw [ht i]
    ring
  simp_rw [h]
  rw [sum_neg_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum,
    deviation_sum a ha]
  unfold eta variance
  ring

/-- Exact bookkeeping, including all three terms for each missing facet. -/
theorem sum_phi (V μ B : ℝ) (a f t u g : ι → ℝ) (ha : ∑ i, a i = 1)
    (ht : ∀ i, t i = 1 - 14/5 * (a i - 1/20) - f i) :
    ∑ i, phi V μ B (a i) (f i) (t i) (u i) (g i) =
      (∑ i, g i) - (∑ i, u i) - B + V + μ -
        (3*V+2*μ) * eta a f + 17/10 * eta a f + missing ι * penalty V μ B := by
  unfold phi
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum,
    sum_const, card_univ, nsmul_eq_mul, offset_sum a f t ha ht, deviation_sum a ha]
  unfold penalty eta variance missing
  ring

/-- The geometric inputs and the scalar inequality force every face term
    to be tight. The allowance can be 0 for a triangle and 3/100 for a disk. -/
theorem force_equality (V μ B ε Q : ℝ) (a f t u g allowance : ι → ℝ)
    (ha : ∑ i, a i = 1)
    (ht : ∀ i, t i = 1 - 14/5 * (a i - 1/20) - f i)
    (hk : 0 ≤ missing ι)
    (hΩ : 0 ≤ V + μ/2)
    (he : ε ≤ 3/800 * missing ι)
    (hgap : 3/800 * (V+μ/2) + 3/100 < penalty V μ B)
    (hradial : B ≤ Q + ∑ i, g i)
    (hupper : Q + ∑ i, u i ≤
      V+μ - (3*V+2*μ)*eta a f + 17/10*eta a f + ε*(V+μ/2))
    (hallow : ∀ i, 0 ≤ allowance i)
    (hcount : ∑ i, allowance i ≤ 3/100 * missing ι)
    (hface : ∀ i, phi V μ B (a i) (f i) (t i) (u i) (g i) ≤ allowance i) :
    Fintype.card ι = 20 ∧ B = Q + ∑ i, g i ∧
    ∀ i, allowance i = 0 ∧ phi V μ B (a i) (f i) (t i) (u i) (g i) = 0 := by
  let P := fun i => phi V μ B (a i) (f i) (t i) (u i) (g i)
  have htotal : ∑ i, P i ≤ ∑ i, allowance i :=
    sum_le_sum (fun i _ => hface i)
  have hid := sum_phi V μ B a f t u g ha ht
  change (∑ i, P i) = _ at hid
  have he' := mul_le_mul_of_nonneg_right he hΩ
  have hz : missing ι = 0 := by
    by_contra hn
    have hp : 0 < missing ι := lt_of_le_of_ne hk (Ne.symm hn)
    have hg := mul_lt_mul_of_pos_left hgap hp
    linarith only [htotal, hid, he', hg, hradial, hupper, hcount]
  have hc : (Fintype.card ι : ℝ) = 20 := by unfold missing at hz; linarith
  have hna : ∑ i, allowance i = 0 := by
    apply le_antisymm
    · rw [hz] at hcount
      linarith
    · exact sum_nonneg (fun i _ => hallow i)
  rw [hz, zero_mul] at hid
  rw [hz] at he'
  have hP : (∑ i, P i) = 0 := by
    linarith only [htotal, hna, hid, he', hradial, hupper]
  have hzP : ∑ i, (allowance i - P i) = 0 := by
    rw [sum_sub_distrib, hP, hna, sub_self]
  refine ⟨?_, ?_, ?_⟩
  · exact_mod_cast hc
  · linarith only [hid, he', hradial, hupper, hP]
  · intro i
    have h1 := (sum_eq_zero_iff_of_nonneg (fun j _ => hallow j)).mp hna i (mem_univ _)
    have h2 := (sum_eq_zero_iff_of_nonneg
      (fun j _ => sub_nonneg.mpr (hface j))).mp hzP i (mem_univ _)
    exact ⟨h1, (sub_eq_zero.mp h2).symm.trans h1⟩

end Steiner
