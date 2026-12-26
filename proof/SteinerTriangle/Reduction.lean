module

public import SteinerTriangle.Comparison

public section

open Set Filter MeasureTheory SteinerVolume SteinerPilot SteinerRadial
open scoped Topology InnerProductSpace Pointwise Classical
noncomputable section
namespace SteinerTriangle

open Steiner SteinerSpread SteinerSection

variable {ι : Type*} [Fintype ι] {n : ι → E} {b d : ι → ℝ}

theorem equation_eight (h : Candidate n b (slack (Fintype.card ι)))
    (hd : ∀ j, 0 < d j) :
    ball ≤ volume.real (body n d) + ∑ i, modelG n b d i ∧
    ∑ i, charge n b d (modelZ n b) i ≤
      μ₀ * Real.sqrt (1 + slack (Fintype.card ι)) * weighted n b d ^ 2 :=
  SteinerRadial.equation_eight h hd (triangle_comparison h.shape)

theorem close_with_triangles (h : Candidate n b (slack (Fintype.card ι)))
    (f : ι → ℝ) (ht : ∀ i, d i = 1 - 14/5 * (area n b i - 1/20) - f i)
    (hf : ∀ i, f i ∈ Icc (0:ℝ) (3/50))
    (hk : diskCount n b ≤ 20 - Fintype.card ι)
    (hface : ∀ i, score n b d f i ≤ budget n b i) :
    Fintype.card ι = 20 ∧ body n d ⊆ Metric.closedBall 0 R ∧
      ∀ i, Nat.card (Sides n b i) = 3 ∧ score n b d f i = 0 ∧
        contribution n d R i = modelG n b d i ∧
        (0 < modelRadius n b d i → modelRadius n b d i < Y R (d i) →
          disk (modelRadius n b d i) ⊆ face n d i ∧ supports n d i = d i ∧
          disk (modelRadius n b d i) ⊆ outerFace n b d i) :=
  SteinerRadial.close_with_radial h f ht hf (triangle_comparison h.shape) hk hface

theorem regular_sections (h : Candidate n b (slack (Fintype.card ι)))
    (f : ι → ℝ) (ht : ∀ i, d i = 1 - 14/5 * (area n b i - 1/20) - f i)
    (hf : ∀ i, f i ∈ Icc (0:ℝ) (3/50))
    (hk : diskCount n b ≤ 20 - Fintype.card ι)
    (hface : ∀ i, score n b d f i ≤ budget n b i)
    (hzero : ∀ i, Nat.card (Sides n b i) = 3 → score n b d f i = 0 →
      d i = 1 ∧ modelRadius n b d i = r) :
    Fintype.card ι = 20 ∧ body n d ⊆ Metric.closedBall 0 R ∧
    ∀ i, Nat.card (Sides n b i) = 3 ∧ d i = 1 ∧ supports n d i = 1 ∧
      disk r ⊆ face n d i ∧ disk r ⊆ outerFace n b d i ∧
      ∀ j : Cuts n i, r ≤ offset n d i j :=
  SteinerRadial.regular_sections h f ht hf (triangle_comparison h.shape) hk hface hzero

open SteinerVolume.PyramidTest in
/-- Regression on the actual facet that disappears when the heights change. -/
theorem pyramid_triangle (z : F) {q u : ℝ} (hq : 0 ≤ q) (hu : 0 ≤ u)
    (he : volume.real (homothet z q (face N H 5)) = volume.real (triangle u)) :
    Dominated (homothet z q (face N H 5)) (triangle u) :=
  triangle_comparison Example.original 5 Example.three z q u hq hu he

end SteinerTriangle

