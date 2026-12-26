module

public import SteinerPilot.Base

public section

open Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace SteinerPilot

theorem swept_deriv (g : ℝ → ℝ → ℝ) (b v : ℝ)
    (hg : ContinuousAt (fun p : Pt => g p.1 p.2) (0,b))
    (hint : ∀ᶠ t in 𝓝 (0 : ℝ), IntervalIntegrable (g t) volume b (b+t*v)) :
    HasDerivAt (fun t => ∫ s in b..(b+t*v), g t s) (v * g 0 b) 0 := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  have hv : 0 < |v| + 1 := by linarith [abs_nonneg v]
  let c := ε / (|v|+1)
  have hcp : 0 < c := div_pos hε hv
  obtain ⟨δ,hδ,hnear⟩ := Metric.continuousAt_iff.mp hg c hcp
  have ht : ∀ᶠ t : ℝ in 𝓝 0, |t| < δ ∧ |t*v| < δ := by
    have h₁ : Continuous fun t : ℝ => |t| := by fun_prop
    have h₂ : Continuous fun t : ℝ => |t*v| := by fun_prop
    exact (h₁.continuousAt.eventually (gt_mem_nhds (by simpa using hδ))).and
      (h₂.continuousAt.eventually (gt_mem_nhds (by simpa using hδ)))
  filter_upwards [ht,hint] with t hx hi
  have hsmall : ∀ s ∈ uIoc b (b+t*v), ‖g t s - g 0 b‖ ≤ c := by
    intro s hs
    have hd : |s-b| < δ := by
      have hcc := mem_uIcc.mp (uIoc_subset_uIcc hs)
      rcases hcc with hcc | hcc <;> rw [abs_lt] <;>
        constructor <;> linarith [hcc.1,hcc.2,(abs_lt.mp hx.2).1,(abs_lt.mp hx.2).2]
    have hdist : dist ((t,s) : Pt) ((0,b) : Pt) < δ := by
      rw [Prod.dist_eq]
      simpa only [Real.dist_eq,sub_zero] using max_lt hx.1 hd
    exact le_of_lt (by simpa only [dist_eq_norm] using hnear hdist)
  have hest := intervalIntegral.norm_integral_le_of_norm_le_const hsmall
  rw [intervalIntegral.integral_sub hi intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left] at hest
  simp only [zero_add, zero_mul, add_zero, intervalIntegral.integral_same, sub_zero, smul_eq_mul,
    Real.norm_eq_abs]
  rw [Real.norm_eq_abs, mul_assoc t v] at hest
  refine hest.trans ?_
  rw [abs_mul, mul_comm |t|, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  calc
    c * |v| ≤ c * (|v| + 1) := mul_le_mul_of_nonneg_left (by linarith) hcp.le
    _ = ε := div_mul_cancel₀ _ hv.ne'

end SteinerPilot
