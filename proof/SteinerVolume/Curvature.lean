module

public import SteinerVolume.Minkowski

public section

open Set Filter MeasureTheory
open scoped Topology InnerProductSpace
noncomputable section
namespace SteinerVolume

/-- A one-point second derivative test, with no continuity hypothesis
on the second derivative away from zero. -/
theorem curvature_at_min {f g : ℝ → ℝ} {d : ℝ}
    (hg : ∀ᶠ x in 𝓝 (0 : ℝ), HasDerivAt f (g x) x)
    (hmin : ∀ᶠ x in 𝓝 (0 : ℝ), f 0 ≤ f x)
    (hg0 : g 0 = 0) (hd : HasDerivAt g d 0) : 0 ≤ d := by
  by_contra! hdneg
  have hneg : ∀ᶠ t in 𝓝[>] (0 : ℝ), g t < 0 := by
    filter_upwards [hd.tendsto_slope_zero_right.eventually (gt_mem_nhds hdneg),
      self_mem_nhdsWithin] with t ht hp
    have htp : 0 < t := hp
    change t⁻¹ • (g (0+t) - g 0) < 0 at ht
    rw [zero_add,hg0,sub_zero,smul_eq_mul] at ht
    by_contra! h
    exact ht.not_ge (mul_nonneg (inv_nonneg.mpr htp.le) h)
  have hright : ∀ᶠ t in 𝓝[>] (0 : ℝ), HasDerivAt f (g t) t ∧ f 0 ≤ f t ∧ g t < 0 :=
    (hg.filter_mono nhdsWithin_le_nhds).and
      ((hmin.filter_mono nhdsWithin_le_nhds).and hneg)
  obtain ⟨b,hb,hseg⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hright
  have hc : ContinuousOn f (Icc 0 b) := by
    intro x hx
    rcases hx.1.eq_or_lt with h|h
    · subst x; exact hg.self_of_nhds.continuousAt.continuousWithinAt
    · exact (hseg (show x ∈ Ioc 0 b from ⟨h,hx.2⟩)).1.continuousAt.continuousWithinAt
  obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope f g hb hc
    (fun x hx => (hseg (show x ∈ Ioc 0 b from ⟨hx.1,hx.2.le⟩)).1)
  have hxneg := (hseg (show x ∈ Ioc 0 b from ⟨hx.1,hx.2.le⟩)).2.2
  have hfb := (hseg (show b ∈ Ioc 0 b from ⟨hb,le_rfl⟩)).2.1
  rw [he] at hxneg
  exact hxneg.not_ge (div_nonneg (sub_nonneg.mpr hfb) (sub_nonneg.mpr hb.le))

/-- Algebraic curvature bound from a cubic majorant. -/
theorem cubic_curvature {f : ℝ → ℝ} {V w m : ℝ} (hp : 0 < V)
    (h0 : f 0 = V) (h1 : HasDerivAt f w 0) (h2 : HasDerivAt (deriv f) (2*m) 0)
    (hd : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ f t)
    (hup : ∀ᶠ t in 𝓝 (0 : ℝ), 27*V^2*f t ≤ (3*V + t*w)^3) :
    m ≤ w^2 / (3*V) := by
  let G (t : ℝ) := (3*V + t*w)^3 - 27*V^2*f t
  let g (t : ℝ) := 3*(3*V+t*w)^2*w - 27*V^2*deriv f t
  have hg : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt G (g t) t := by
    filter_upwards [hd] with t ht
    exact (cubic_deriv (3*V) w t).fun_sub (ht.hasDerivAt.const_mul _)
  have hmin : ∀ᶠ t in 𝓝 (0 : ℝ), G 0 ≤ G t := by
    filter_upwards [hup] with t ht
    have hG : G 0 = 0 := by unfold G; rw [h0]; ring
    rw [hG]
    exact sub_nonneg.mpr ht
  have hg0 : g 0 = 0 := by unfold g; rw [h1.deriv]; ring
  have hdiff := ((((((hasDerivAt_id' (0:ℝ)).mul_const w).const_add (3*V)).fun_pow 2
      ).const_mul 3).mul_const w).fun_sub (h2.const_mul (27*V^2))
  have hcur := curvature_at_min hg hmin hg0 hdiff
  norm_num at hcur
  apply (le_div_iff₀ (by positivity)).mpr
  apply le_of_mul_le_mul_left _ (show 0 < 18*V by positivity)
  linarith only [hcur]

end SteinerVolume
