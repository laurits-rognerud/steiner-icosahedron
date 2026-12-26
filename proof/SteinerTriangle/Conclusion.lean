module

public import SteinerTriangle.Ratio

public section

open Set Filter MeasureTheory SteinerVolume SteinerPilot SteinerRadial
open scoped Topology InnerProductSpace Pointwise Classical
noncomputable section
namespace SteinerTriangle

open Steiner SteinerSpread SteinerSection

variable {ι : Type*} [Fintype ι] {n : ι → E} {b d : ι → ℝ}

/-- Once the simultaneous scalar bounds, their zero case and the count
are supplied, the sharp ratio and the shapes of all actual facets follow.
No separate planar comparison hypothesis or rigidity hypothesis is used. -/
theorem equality_faces (h : Candidate n b (slack (Fintype.card ι)))
    (f : ι → ℝ) (ht : ∀ i, d i = 1 - 14/5 * (area n b i - 1/20) - f i)
    (hf : ∀ i, f i ∈ Icc (0:ℝ) (3/50))
    (hk : diskCount n b ≤ 20 - Fintype.card ι)
    (hface : ∀ i, score n b d f i ≤ budget n b i)
    (hzero : ∀ i, Nat.card (Sides n b i) = 3 → score n b d f i = 0 →
      d i = 1 ∧ modelRadius n b d i = r) :
    Fintype.card ι = 20 ∧ c * volume.real (body n b)^2 = 1 ∧
      volume.real (body n d) = V₀ ∧ body n d ⊆ Metric.closedBall 0 R ∧
      ∀ i, Nat.card (Sides n b i) = 3 ∧ area n b i = 1/20 ∧ f i = 0 ∧
        d i = 1 ∧ supports n d i = 1 ∧ face n d i = outerFace n b d i ∧
        Centered (face n d i) r ∧
        ∃ z : F, face n d i = homothet z (Real.sqrt (3*V₀)) (face n b i) := by
  obtain ⟨h20,hsub,hall⟩ := close_with_triangles h f ht hf hk hface
  have hz (i : ι) := hzero i (hall i).1 (hall i).2.1
  have hd (i : ι) : d i = 1 := (hz i).1
  have hd' (i : ι) : 0 < d i := by rw [hd]; exact one_pos
  have ha := equal_areas h h20 f ht hf hd
  have hp : 0 < r := by linarith only [r_bounds.1]
  have hs (i : ι) : supports n d i = 1 ∧ face n d i = outerFace n b d i ∧
      Centered (face n d i) r := by
    have hh := tight_section h hd' (hall i).1 (hall i).2.2.1
      (by rw [(hz i).2]; exact hp) (by rw [(hz i).2,hd,regular_Y])
    rwa [hd i,(hz i).2] at hh
  have hc (i : ι) := (hs i).2.2
  refine ⟨h20,exact_ratio h h20 hd hc,volume_model h h20 hd hc,hsub,fun i => ?_⟩
  exact ⟨(hall i).1,(ha i).1,(ha i).2,hd i,(hs i).1,(hs i).2.1,hc i,
    original_scale h hd' (hall i).1 (ha i).1 (hs i).2.1 (hc i)⟩

end SteinerTriangle

