module

public import SteinerSpread.Charges
public import SteinerSection.Comparison

public section

open Set Filter MeasureTheory SteinerVolume
open scoped Topology InnerProductSpace Classical
noncomputable section
namespace SteinerSpread

open Steiner SteinerSection
variable {ι : Type*} [Fintype ι] {n : ι → E} {b d : ι → ℝ} {ε : ℝ}

theorem missing_nonneg (hk : Fintype.card ι ≤ 20) : 0 ≤ missing ι := by
  unfold missing
  exact sub_nonneg.mpr (by exact_mod_cast hk)

theorem slack_le_missing (hk : Fintype.card ι ≤ 20) :
    slack (Fintype.card ι) ≤ 3/800 * missing ι := by
  have h : ((min (20 - Fintype.card ι) 2 : ℕ) : ℝ) ≤ ((20 - Fintype.card ι : ℕ) : ℝ) := by
    exact_mod_cast (min_le_left (20 - Fintype.card ι) 2)
  rw [Nat.cast_sub hk] at h
  rw [Nat.cast_ofNat] at h
  exact mul_le_mul_of_nonneg_left h (by norm_num)

theorem R_range : 114/100 < R ∧ R < 63/50 := by
  have he := Real.sq_sqrt (show 0 ≤ 1+4*r^2 by positivity)
  unfold R
  have h1 : (0.38196601 : ℝ)^2 ≤ r^2 :=
    (sq_le_sq₀ (by norm_num) (by linarith [r_bounds.1])).mpr r_bounds.1.le
  have h2 : r^2 ≤ (0.381966015 : ℝ)^2 :=
    (sq_le_sq₀ (by linarith [r_bounds.1]) (by norm_num)).mpr r_bounds.2.le
  constructor
  · by_contra! h
    nlinarith only [he,h1,h,Real.sqrt_nonneg (1+4*r^2)]
  · by_contra! h
    nlinarith only [he,h2,h]

/-- The comparison radii are in the scalar domain, without assuming
that the requested planes support facets of the new body. -/
theorem radius_range (h : Candidate n b (slack (Fintype.card ι)))
    (hd : ∀ i, 0 < d i) {Z : ι → ℝ} (hz : ∀ i, 0 < Z i) (i : ι) :
    0 ≤ radius n b d Z i ∧ radius n b d Z i < 63/50 := by
  have hc := compact_other h.heights h.shape.compact d
  have hne : (body n d).Nonempty := (origin_inside hd).nonempty
  have hs := supports_pos h.shape.unit hd hc i
  have hm := (support_section h.shape hc hne i).1
  have hx := (strengthened_five h i).2.2.1
  have hr : 0 ≤ R := by linarith [R_range.1]
  constructor
  · exact le_min (Real.sqrt_nonneg _) (div_nonneg (mul_nonneg hs.le hm)
      (mul_pos (mul_pos (hd i) hx) (hz i)).le)
  · have h1 := Real.sqrt_le_sqrt (sub_le_self (R^2) (sq_nonneg (d i)))
    rw [Real.sqrt_sq hr] at h1
    exact lt_of_le_of_lt (min_le_left _ _) (h1.trans_lt R_range.2)

/-- Bridge to the previous scalar summation. The radial integral
estimate, scalar inequalities, simultaneous choice and counting still
appear as hypotheses. The spread and the two comparison upper bounds
are proved here for the actual distances. -/
theorem close_with_spread (h : Candidate n b (slack (Fintype.card ι)))
    (f Z g allowance : ι → ℝ)
    (ht : ∀ i, d i = 1 - 14/5 * (area n b i - 1/20) - f i)
    (hf : ∀ i, f i ∈ Icc (0:ℝ) (3/50)) (hz : ∀ i, 0 < Z i)
    (hradial : ball ≤ volume.real (body n d) + ∑ i, g i)
    (hallow : ∀ i, 0 ≤ allowance i)
    (hcount : ∑ i, allowance i ≤ 3/100 * missing ι)
    (hface : ∀ i, phi V₀ μ₀ ball (area n b i) (f i) (d i)
        (charge n b d Z i) (g i) ≤ allowance i) :
    Fintype.card ι = 20 ∧ ball = volume.real (body n d) + ∑ i, g i ∧
      ∀ i, allowance i = 0 ∧ phi V₀ μ₀ ball (area n b i) (f i) (d i)
        (charge n b d Z i) (g i) = 0 := by
  have hd (i : ι) : 0 < d i :=
    (show (0:ℝ) < 311/450 by norm_num).trans (distance_range h hf ht i).1
  have hvol := h.volume_upper hd
  have hcharge := charge_bound h hd hz
  rw [weight_identity h ht] at hvol hcharge
  exact Steiner.close _ _ _ _ _ _ _ _ h.surface h.area_nonneg ht hf
    (missing_nonneg h.count) h.nonneg (slack_le_missing h.count)
    (draft_spread h (slack_bounds _).2) hradial hvol hcharge hallow hcount hface

end SteinerSpread
