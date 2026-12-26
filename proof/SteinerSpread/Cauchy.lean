module

public import SteinerSpread.Spread

public section

open Set Filter MeasureTheory SteinerVolume
open scoped Topology InnerProductSpace Classical
noncomputable section
namespace SteinerSpread

open Steiner SteinerSection
open Finset

variable {ι : Type*} [Fintype ι] {a : ι → ℝ} {n : ι → E} {b : ι → ℝ}

/-- Cauchy–Schwarz on exactly the entries that represent real facets. -/
theorem sum_sq_card (ha : ∑ i, a i = 1) :
    1 ≤ (Fintype.card ι : ℝ) * (variance a + 1/20) := by
  have h := sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => (1:ℝ)) a
  rw [variance_eq a ha,sub_add_cancel]
  simpa [ha] using h

/-- Removing i first retains the additional information that all
20−n padded entries are zero. -/
theorem remaining_sq (ha : ∑ i, a i = 1) (i : ι) :
    (1 - a i)^2 ≤ ((Fintype.card ι : ℝ)-1) * (variance a + 1/20 - a i^2) := by
  have h := sum_mul_sq_le_sq_mul_sq (Finset.univ.erase i) (fun _ => (1:ℝ)) a
  rw [variance_eq a ha,sub_add_cancel]
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,card_univ,mul_one,
    sum_erase_eq_sub (mem_univ i),ha] at h
  exact h

theorem facet_count (h : Candidate n b (slack (Fintype.card ι))) : 17 ≤ Fintype.card ι := by
  have hcs := sum_sq_card h.surface
  have hv := uniform_spread h
  by_contra! hlt
  have hh : (Fintype.card ι : ℝ) ≤ 16 := by
    exact_mod_cast (show Fintype.card ι ≤ 16 by omega)
  have hs : 0 ≤ (Fintype.card ι : ℝ) := by positivity
  have hm := mul_le_mul_of_nonneg_left (show variance (area n b) + 1/20 ≤
      21/2000 + 1/20 by linarith only [hv]) hs
  linarith only [hcs,hm,hh]

/-- The no-penalty case has a little further slack. This rational
threshold suffices to put sqrt(20 aᵢ) below 5/3. -/
theorem twenty_margin :
    V₀ * (1+0) * (1 - 11/5 * (8317/1000000))^3 + 1/250000 <
      lowerVol (8317/1000000) (11/5 * (8317/1000000)) := by
  norm_num [lowerVol,H,capVol]
  linarith only [Real.pi_gt_d6,V_bounds.2]

theorem twenty_spread (h : Candidate n b 0) :
    variance (area n b) < 8317/1000000 := by
  have ht : Trial (8317/1000000) (11/5 * (8317/1000000)) := by
    constructor <;> norm_num
  apply h.spread_of_trial ht
  linarith only [twenty_margin]

end SteinerSpread
