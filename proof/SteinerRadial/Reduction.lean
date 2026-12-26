module

public import SteinerRadial.Tight

@[expose] public section

open Set Filter MeasureTheory SteinerVolume
open scoped Topology InnerProductSpace Pointwise Classical
noncomputable section
namespace SteinerRadial

open Steiner SteinerSpread SteinerSection

variable {ι : Type*} [Fintype ι] {n : ι → E} {b d : ι → ℝ} {i : ι}

/-- Equality in the model sum leaves no room for any individual loss or
for any part of Q outside the ball. -/
theorem model_equality (h : Candidate n b (slack (Fintype.card ι)))
    (hd : ∀ j, 0 < d j) (hc : TriangleComparison n b)
    (he : ball = volume.real (body n d) + ∑ i, modelG n b d i) :
    body n d ⊆ Metric.closedBall 0 R ∧ ∀ i, contribution n d R i = modelG n b d i := by
  have hk := compact_other h.heights h.shape.compact d
  have hle (i : ι) (_ : i ∈ Finset.univ) := model_bound h hd hc i
  have h₁ : ball ≤ volume.real (body n d) + ∑ i, contribution n d R i :=
    radial_bound R_pos.le h.shape.unit hd hk
  have h₂ := Finset.sum_le_sum hle
  have he' : ball = volume.real (body n d) + ∑ i, contribution n d R i :=
    le_antisymm h₁ ((add_le_add_right h₂ _).trans he.ge)
  have hs : ∑ i, contribution n d R i = ∑ i, modelG n b d i :=
    add_left_cancel (he'.symm.trans he)
  exact ⟨(equality_iff R_pos.le h.shape.unit hd hk (distinct_normals h.shape.exposed)).mp he',
    fun i => (Finset.sum_eq_sum_iff_of_le hle).mp hs i (Finset.mem_univ i)⟩

def score (n : ι → E) (b d f : ι → ℝ) (i : ι) : ℝ :=
  phi V₀ μ₀ ball (area n b i) (f i) (d i) (charge n b d (modelZ n b) i) (modelG n b d i)

/-- The previous reduction with the actual radial terms and model factors.
The explicit hypotheses left here are the candidate, a simultaneous choice
of offsets, the planar triangle comparison, counting and the scalar bound. -/
theorem close_with_radial (h : Candidate n b (slack (Fintype.card ι)))
    (f : ι → ℝ) (ht : ∀ i, d i = 1 - 14/5 * (area n b i - 1/20) - f i)
    (hf : ∀ i, f i ∈ Icc (0:ℝ) (3/50)) (hc : TriangleComparison n b)
    (hk : diskCount n b ≤ 20 - Fintype.card ι)
    (hface : ∀ i, score n b d f i ≤ budget n b i) :
    Fintype.card ι = 20 ∧ body n d ⊆ Metric.closedBall 0 R ∧
      ∀ i, Nat.card (Sides n b i) = 3 ∧ score n b d f i = 0 ∧
        contribution n d R i = modelG n b d i ∧
        (0 < modelRadius n b d i → modelRadius n b d i < Y R (d i) →
          disk (modelRadius n b d i) ⊆ face n d i ∧ supports n d i = d i ∧
          disk (modelRadius n b d i) ⊆ outerFace n b d i) := by
  have hd (i : ι) : 0 < d i :=
    (show (0:ℝ) < 311/450 by norm_num).trans (distance_range h hf ht i).1
  have ha (i : ι) : 0 ≤ budget n b i := by unfold budget; split <;> norm_num
  obtain ⟨h20,he,hs⟩ := close_with_spread h f (modelZ n b) (modelG n b d) (budget n b)
    ht hf (modelZ_pos n b) (equation_eight h hd hc).1 ha (budget_bound h.count hk) hface
  obtain ⟨hsub,heq⟩ := model_equality h hd hc he
  refine ⟨h20,hsub,fun i => ?_⟩
  have hi : Nat.card (Sides n b i) = 3 := by
    by_contra hne
    have hv := (hs i).1
    rw [budget,ite_eq_right hne] at hv
    norm_num at hv
  exact ⟨hi,(hs i).2,heq i,tight_triangle h hd hc hi (heq i)⟩

end SteinerRadial

