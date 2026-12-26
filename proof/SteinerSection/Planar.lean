module

public import SteinerSection.Base

public section

open Set Filter MeasureTheory SteinerVolume
open scoped Topology InnerProductSpace Pointwise Classical
noncomputable section
namespace SteinerSection

theorem area_scale (S : Set F) {t : ℝ} (ht : 0 ≤ t) :
    volume.real (t • S) = t ^ 2 * volume.real S := by
  rw [measureReal_def, Measure.addHaar_smul_of_nonneg volume ht,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  simp [F,measureReal_def]

theorem brunn_plane {P K : Set F} (hc : IsCompact P) (hp : P.Nonempty)
    (hk : IsCompact K) (hne : K.Nonempty) {t : ℝ} (ht : 0 ≤ t) :
    (Real.sqrt (volume.real P) + t * Real.sqrt (volume.real K))^2 ≤
      volume.real (P + t • K) := by
  have hb : Real.sqrt (volume.real P) + Real.sqrt (volume.real (t • K)) ≤
      Real.sqrt (volume.real (P + t • K)) := by
    have h := brunn_compact (d := 1) hp hc (hne.smul_set (a := t)) (hk.smul t)
    simp only [Real.sqrt_eq_rpow,one_div]
    norm_num at h ⊢
    exact h
  rw [area_scale K ht,Real.sqrt_mul (by positivity),Real.sqrt_sq ht] at hb
  have h := (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mpr hb
  rwa [Real.sq_sqrt measureReal_nonneg] at h

theorem square_deriv (a k : ℝ) : HasDerivAt (fun t => (a + t*k)^2) (2*a*k) 0 := by
  have h := (((hasDerivAt_id' (0 : ℝ)).mul_const k).const_add a).fun_pow 2
  norm_num at h
  exact h

/-- Planar comparison for any compact nonempty summand, even when it
has area zero. Only right-hand inclusions are needed. -/
theorem planar_comparison {P K : Set F} {R : ℝ → Set F} {m : ℝ}
    (hc : IsCompact P) (hp : P.Nonempty) (ha : 0 < volume.real P)
    (hk : IsCompact K) (hne : K.Nonempty) (h0 : R 0 = P)
    (hd : HasDerivAt (fun t => volume.real (R t)) (2*m) 0)
    (hsub : ∀ᶠ t in 𝓝[>] (0 : ℝ), IsCompact (R t) ∧ P + t • K ⊆ R t) :
    0 ≤ m ∧ volume.real K ≤ m^2 / volume.real P := by
  have h : 2 * Real.sqrt (volume.real P) * Real.sqrt (volume.real K) ≤ 2*m := by
    refine deriv_order_right (square_deriv _ _) hd ?_ ?_
    · rw [zero_mul,add_zero, Real.sq_sqrt ha.le,h0]
    filter_upwards [hsub,self_mem_nhdsWithin] with t ht ht'
    exact (brunn_plane hc hp hk hne (show (0:ℝ) < t from ht').le).trans
      (measureReal_mono ht.2 ht.1.measure_lt_top.ne)
  have hr : Real.sqrt (volume.real P * volume.real K) ≤ m := by
    rw [Real.sqrt_mul ha.le]
    linarith
  obtain ⟨hm,hsq⟩ := Real.sqrt_le_iff.mp hr
  exact ⟨hm,(le_div_iff₀ ha).mpr (by rwa [mul_comm])⟩

end SteinerSection
