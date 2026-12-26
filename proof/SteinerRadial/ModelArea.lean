module

public import SteinerRadial.Model

public section

open Set Filter MeasureTheory SteinerVolume
open scoped Topology InnerProductSpace Pointwise Classical
noncomputable section
namespace SteinerRadial

open SteinerPilot

theorem point_preserving : MeasurePreserving point :=
  (PiLp.volume_preserving_toLp (Fin 2)).comp (volume_preserving_finTwoArrow ℝ).symm

theorem model_slice (b x y : ℝ) :
    point (x,y) ∈ triangle b ↔ x ∈ Icc (-2*b) b ∧
      y ∈ Icc (-((x+2*b)/Real.sqrt 3)) ((x+2*b)/Real.sqrt 3) := by
  change x ≤ b ∧ Real.sqrt 3 * |y| ≤ x + 2*b ↔ _
  have hp : 0 < Real.sqrt 3 := by positivity
  rw [mul_comm,← le_div_iff₀ hp,abs_le,mem_Icc,mem_Icc]
  constructor
  · rintro ⟨hx,h₁,h₂⟩
    have hn : 0 ≤ (x+2*b)/Real.sqrt 3 := by linarith
    have hn' := (le_div_iff₀ hp).mp hn
    exact ⟨⟨by linarith,hx⟩,h₁,h₂⟩
  · exact fun h => ⟨h.1.2,h.2⟩

theorem width_integral (b : ℝ) :
    (∫ x in (-2*b)..b, 2*((x+2*b)/Real.sqrt 3)) = 3*Real.sqrt 3*b^2 := by
  let f (x : ℝ) := (x + 2*b)^2 / Real.sqrt 3
  have hd (x : ℝ) : HasDerivAt f (2*((x+2*b)/Real.sqrt 3)) x := by
    have h := (((hasDerivAt_id' x).add_const (2*b)).fun_pow 2).div_const (Real.sqrt 3)
    convert h using 1
    norm_num
    ring
  have hc : Continuous fun x => 2*((x+2*b)/Real.sqrt 3) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    (hc.intervalIntegrable _ _)]
  unfold f
  rw [← sub_div,div_eq_iff (by positivity : Real.sqrt 3 ≠ 0)]
  linear_combination -3*b^2 * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)

/-- Area normalization for the explicit triangular model, including b = 0. -/
theorem triangle_area {b : ℝ} (hb : 0 ≤ b) : volume.real (triangle b) = 3*Real.sqrt 3*b^2 := by
  let T := point ⁻¹' triangle b
  have hk := triangle_compact hb
  have hm : MeasurableSet T := point_preserving.measurable hk.measurableSet
  have hf : volume T ≠ ⊤ := by
    unfold T
    rw [point_preserving.measure_preimage hk.measurableSet.nullMeasurableSet]
    exact hk.measure_lt_top.ne
  let f : ℝ × ℝ → ℝ := T.indicator 1
  have hi : Integrable f (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (integrable_indicator_iff hm).mpr (integrableOn_const hf)
  have he : (fun x => ∫ y, f (x,y)) =
      (Icc (-2*b) b).indicator (fun x => 2*((x+2*b)/Real.sqrt 3)) := by
    funext x
    by_cases hx : x ∈ Icc (-2*b) b
    · let w := (x+2*b)/Real.sqrt 3
      have hw : 0 ≤ w := div_nonneg (by linarith [hx.1]) (by positivity)
      have he : (fun y => f (x,y)) = (Icc (-w) w).indicator 1 := by
        funext y
        simp only [f,T,indicator_apply,mem_preimage,model_slice,hx,true_and,Pi.one_apply,w]
      rw [he,integral_indicator_one measurableSet_Icc,Real.volume_real_Icc,indicator_of_mem hx,
        max_eq_left (by linarith : 0 ≤ w - -w)]
      exact (show w - -w = 2*w by ring)
    · have he : (fun y => f (x,y)) = 0 := by
        funext y
        have hxy : (x,y) ∉ T := fun h => hx ((model_slice b x y).mp h).1
        exact indicator_of_notMem hxy _
      rw [he,indicator_of_notMem hx]
      simp
  rw [← point_preserving.measureReal_preimage hk.measurableSet.nullMeasurableSet]
  change volume.real T = _
  rw [← integral_indicator_one hm,Measure.volume_eq_prod,integral_prod f hi,he,
    integral_indicator measurableSet_Icc,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (show -2*b ≤ b by linarith),width_integral]

end SteinerRadial

