module

public import SteinerTriangle.Conclusion

@[expose] public section

open Set Filter MeasureTheory SteinerVolume SteinerPilot SteinerRadial
open scoped Topology InnerProductSpace Pointwise Classical
noncomputable section
namespace SteinerTriangle

open Steiner SteinerSpread SteinerSection

variable {ι : Type*} [Fintype ι] {n : ι → E} {b d : ι → ℝ}

/-- The remaining local inputs, recorded explicitly. Only candidates near
the threshold need these inputs in the normalized reduction below. -/
def LocalBounds (n : ι → E) (b : ι → ℝ) : Prop :=
  diskCount n b ≤ 20 - Fintype.card ι ∧
  ∃ f d : ι → ℝ,
    (∀ i, d i = 1 - 14/5 * (area n b i - 1/20) - f i) ∧
    (∀ i, f i ∈ Icc (0:ℝ) (3/50)) ∧
    (∀ i, score n b d f i ≤ budget n b i) ∧
    ∀ i, Nat.card (Sides n b i) = 3 → score n b d f i = 0 →
      d i = 1 ∧ modelRadius n b d i = r

/-- For surface area one, conditional on the remaining inputs, either the
strong bound is strict or the sharp constant is attained with 20 congruent
equilateral facets. The last clause concerns the original body. -/
theorem normalized_bound (h : Original n b) (hb : ∀ i, 0 < b i)
    (hs : ∑ i, area n b i = 1) (hk : Fintype.card ι ≤ 20)
    (hl : Candidate n b (slack (Fintype.card ι)) → LocalBounds n b) :
    c * (1 + slack (Fintype.card ι)) * volume.real (body n b)^2 < 1 ∨
    (Fintype.card ι = 20 ∧ c * volume.real (body n b)^2 = 1 ∧
      ∀ i, Nat.card (Sides n b i) = 3 ∧ area n b i = 1/20 ∧
        ∃ z : F, Centered (homothet z (Real.sqrt (3*V₀)) (face n b i)) r) := by
  by_cases he : c * (1 + slack (Fintype.card ι)) * volume.real (body n b)^2 < 1
  · exact Or.inl he
  have hc : Candidate n b (slack (Fintype.card ι)) := by
    refine ⟨h,hb,hk,hs,by unfold slack; positivity,?_⟩
    exact (div_le_iff₀ (pow_pos (SteinerVolume.volume_pos h.inside h.compact) 2)).mpr
      (le_of_not_gt he)
  obtain ⟨hcount,f,d,ht,hf,hface,hzero⟩ := hl hc
  obtain ⟨h20,heq,_,_,ha⟩ := equality_faces hc f ht hf hcount hface hzero
  refine Or.inr ⟨h20,heq,fun i => ?_⟩
  obtain ⟨hi,har,_,_,_,_,hr,z,hz⟩ := ha i
  exact ⟨hi,har,z,hz ▸ hr⟩

end SteinerTriangle

