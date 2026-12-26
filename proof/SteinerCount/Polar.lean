module

public import SteinerTriangle

@[expose] public section

open Set Filter MeasureTheory SteinerVolume SteinerSection SteinerRadial
open scoped Topology InnerProductSpace Pointwise Classical
noncomputable section
namespace SteinerCount

variable {X : Finset E} {o v w y : E}

def hull (X : Finset E) := convexHull ℝ (X : Set E)

theorem hull_compact (X : Finset E) : IsCompact (hull X) :=
  X.finite_toSet.isCompact_convexHull ℝ

/-- Polar after translating an interior point to zero. -/
def polar (X : Finset E) (o : E) :=
  {v : E | ∀ y ∈ X, inner ℝ v (y-o) ≤ 1}

theorem polar_hull (hv : v ∈ polar X o) (hy : y ∈ hull X) :
    inner ℝ v (y-o) ≤ 1 := by
  let S := {z | inner ℝ v (z-o) ≤ 1}
  have hc : Convex ℝ S := by
    intro x hx z hz a c ha hc he
    have heq : a • x + c • z - o = a • (x-o) + c • (z-o) := by
      rw [smul_sub,smul_sub,sub_add_sub_comm,← add_smul,he,one_smul]
    change inner ℝ v (_ - _) ≤ 1
    rw [heq,inner_add_right,inner_smul_right,inner_smul_right]
    exact (add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hz hc)).trans_eq
      (by simpa using he)
  exact convexHull_min (show (X : Set E) ⊆ S from fun _ h => hv _ h) hc hy

/-- An interior ball gives a uniform bound in every polar direction. -/
theorem inball_dot {δ : ℝ} (hd : 0 < δ) (ho : Metric.closedBall o δ ⊆ hull X)
    (hv : v ≠ 0) : ∃ y ∈ hull X, inner ℝ v (y-o) = δ*‖v‖ := by
  have hp := norm_pos_iff.mpr hv
  refine ⟨o + (δ/‖v‖) • v,ho ?_,?_⟩
  · rw [Metric.mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
      abs_of_pos (div_pos hd hp),div_mul_cancel₀ _ hp.ne']
  · rw [add_sub_cancel_left,inner_smul_right,real_inner_self_eq_norm_sq,sq,
      ← mul_assoc,div_mul_cancel₀ _ hp.ne']

theorem polar_compact (ho : o ∈ interior (hull X)) : IsCompact (polar X o) := by
  obtain ⟨δ,hd,hi⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp ho)
  refine (isCompact_closedBall (0:E) (1/δ)).of_isClosed_subset ?_ ?_
  · unfold polar
    simp only [ofPred_forall]
    exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_le (by fun_prop) continuous_const
  · intro v hv
    rw [Metric.mem_closedBall,dist_zero_right,le_div_iff₀ hd,mul_comm]
    by_cases h : v = 0
    · simp [h]
    obtain ⟨y,hy,he⟩ := inball_dot hd hi h
    exact he.ge.trans (polar_hull hv hy)

/-- Separation by the residual at the closest point. Normalize it using
the interior ball to obtain a polar vector. -/
theorem polar_separates (ho : o ∈ interior (hull X)) (hy : y ∉ hull X) :
    ∃ v ∈ polar X o, 1 < inner ℝ v (y-o) := by
  have hc : Convex ℝ (hull X) := convex_convexHull _ _
  obtain ⟨p,hp,hd⟩ := exists_norm_eq_iInf_of_complete_convex ⟨o,interior_subset ho⟩
    (hull_compact X).isComplete hc y
  have hn := (norm_eq_iInf_iff_real_inner_le_zero hc hp).mp hd
  have hne : y-p ≠ 0 := sub_ne_zero.mpr (fun he => hy (he ▸ hp))
  let r := inner ℝ (y-p) (p-o)
  have hr (x : E) (hx : x ∈ hull X) : inner ℝ (y-p) (x-o) ≤ r := by
    rw [← sub_add_sub_cancel x p o,inner_add_right]
    exact add_le_of_nonpos_left (hn x hx)
  have hpos : 0 < r := by
    obtain ⟨δ,hδ,hi⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp ho)
    obtain ⟨z,hz,he⟩ := inball_dot hδ hi hne
    exact (mul_pos hδ (norm_pos_iff.mpr hne)).trans_le (he.ge.trans (hr z hz))
  refine ⟨r⁻¹ • (y-p),?_,?_⟩
  · intro x hx
    rw [real_inner_smul_left,inv_mul_le_iff₀ hpos,mul_one]
    exact hr x (subset_convexHull ℝ (X : Set E) hx)
  · rw [real_inner_smul_left,lt_inv_mul_iff₀ hpos,mul_one,
      ← sub_add_sub_cancel y p o,inner_add_right,real_inner_self_eq_norm_sq]
    exact lt_add_of_pos_left _ (pow_pos (norm_pos_iff.mpr hne) 2)

end SteinerCount

