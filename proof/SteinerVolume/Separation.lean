module

public import SteinerVolume.Body

public section

open Set Filter MeasureTheory
open scoped Topology InnerProductSpace
noncomputable section
namespace SteinerVolume

open SteinerPilot in
private theorem plane_dependence {a b x y : F} (hne : x ≠ y)
    (ha : inner ℝ a x = inner ℝ a y) (hb : inner ℝ b x = inner ℝ b y) (r s : F) :
    inner ℝ a r * inner ℝ b s = inner ℝ b r * inner ℝ a s := by
  simp only [← proj_inner, proj, coords] at ha hb ⊢
  have hd : a 0 * b 1 - a 1 * b 0 = 0 := by
    by_contra h
    have h0 : x 0 = y 0 := by
      apply sub_eq_zero.mp
      apply (mul_eq_zero.mp (show (a 0 * b 1 - a 1 * b 0) * (x 0 - y 0) = 0 by
        linear_combination b 1 * ha - a 1 * hb)).resolve_left h
    have h1 : x 1 = y 1 := by
      apply sub_eq_zero.mp
      apply (mul_eq_zero.mp (show (a 0 * b 1 - a 1 * b 0) * (x 1 - y 1) = 0 by
        linear_combination a 0 * hb - b 0 * ha)).resolve_left h
    exact hne (by ext i; fin_cases i; exact h0; exact h1)
  linear_combination (r 0 * s 1 - r 1 * s 0) * hd

/-- Two collinear restrictions would force one common coefficient to
have opposite signs at the two strict facet witnesses. -/
private theorem sign_obstruction {a b c d p q r s : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (hs : 0 < s)
    (h₁ : a * (q - d*p) = b * (0 - c*p))
    (h₂ : a * (0 - d*r) = b * (s - c*r)) : False := by
  have hleft : 0 < (a*d - b*c)*p := by
    linarith only [h₁, mul_pos ha hq]
  have hright : (a*d - b*c)*r < 0 := by
    linarith only [h₂, mul_pos hb hs]
  rcases le_total (a*d - b*c) 0 with h|h
  · exact hleft.not_ge (mul_nonpos_of_nonpos_of_nonneg h hp.le)
  · exact hright.not_ge (mul_nonneg h hr.le)

variable {ι : Type*} {n : ι → E} {b : ι → ℝ} {i j k : ι}

/-- The traces of two other planes cannot coincide in a true facet.
This uses exposure of all three planes, without a simplicity assumption. -/
theorem traces_separate (hs : Exposed n b) (hn : ‖n i‖ = 1)
    (hj : j ≠ i) (hk : k ≠ i) (hkj : k ≠ j) :
    {x : F | inner ℝ (tangent (n i) (n j)) x = b j - inner ℝ (n i) (n j) * b i ∧
             inner ℝ (tangent (n i) (n k)) x = b k - inner ℝ (n i) (n k) * b i}.Subsingleton := by
  intro x hx y hy
  by_contra hne
  obtain ⟨o,ho,ho'⟩ := hs i
  obtain ⟨w,hw,hw'⟩ := hs j
  obtain ⟨u,hu,hu'⟩ := hs k
  let D (l : ι) (z : E) := b l - inner ℝ (n l) z
  have hdiff (l : ι) (z : E)
      (he : inner ℝ (tangent (n i) (n l)) x = b l - inner ℝ (n i) (n l) * b i) :
      inner ℝ (tangent (n i) (n l)) (x - (split (n i) z).2) =
        D l z - inner ℝ (n i) (n l) * D i z := by
    unfold D
    rw [inner_sub_right, he, inner_split hn (n l) z]
    ring
  have hio : D i o = 0 := sub_eq_zero.mpr ho.symm
  have hjw : D j w = 0 := sub_eq_zero.mpr hw.symm
  have hku : D k u = 0 := sub_eq_zero.mpr hu.symm
  have hrel (z : E) :
      D j o * (D k z - inner ℝ (n i) (n k) * D i z) =
      D k o * (D j z - inner ℝ (n i) (n j) * D i z) := by
    have hd := plane_dependence hne (hx.1.trans hy.1.symm) (hx.2.trans hy.2.symm)
      (x - (split (n i) o).2) (x - (split (n i) z).2)
    rw [hdiff j o hx.1, hdiff k o hx.2, hdiff j z hx.1, hdiff k z hx.2, hio,
      mul_zero, mul_zero, sub_zero, sub_zero] at hd
    exact hd
  have h₁ := hrel w
  have h₂ := hrel u
  rw [hjw] at h₁
  rw [hku] at h₂
  exact sign_obstruction (sub_pos.mpr (ho' j hj)) (sub_pos.mpr (ho' k hk))
    (sub_pos.mpr (hw' i hj.symm)) (sub_pos.mpr (hw' k hkj))
    (sub_pos.mpr (hu' i hk.symm)) (sub_pos.mpr (hu' j hkj.symm)) h₁ h₂

end SteinerVolume
