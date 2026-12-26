module

public import SteinerScalar.Central

public section

open Set Filter MeasureTheory SteinerVolume SteinerSection SteinerRadial
open scoped Topology InnerProductSpace Pointwise Classical
noncomputable section
namespace SteinerScalar
open Steiner SteinerSpread SteinerCount

variable {X : Finset E} {m : ℕ} {S : ℝ}

/-- No scalar, counting or classification premise. -/
theorem sharp_inequality (hx : X.card ≤ 12) (hi : (interior (hull X)).Nonempty)
    (hs : HasSurface (hull X) m S) :
    c * volume.real (hull X)^2 ≤ S^3 ∧
    (S^3 = c * volume.real (hull X)^2 →
      m = 20 ∧ X.card = 12 ∧ EquilateralFaces (hull X) S) ∧
    (Regular (hull X) → S^3 = c * volume.real (hull X)^2) ∧
    (m < 20 → c * (1+slack m) * volume.real (hull X)^2 < S^3) :=
  sharp_hull scalar_input hx hi hs

theorem eleven_strict (hx : X.card ≤ 11) (hi : (interior (hull X)).Nonempty)
    (hs : HasSurface (hull X) m S) :
    m ≤ 18 ∧ c * (1+3/400) * volume.real (hull X)^2 < S^3 :=
  eleven_gap scalar_input hx hi hs

/-- The original statement, with the forward equality direction
expressed as necessary equilateral face data. -/
theorem twelve_vertices (X : Finset Space) (hx : X.card ≤ 12) :
    let P := convexHull ℝ (X : Set Space)
    (interior P).Nonempty →
    (∃ n S, HasSurface P n S) ∧
    ∀ n S, HasSurface P n S →
      let V := volume.real P
      0 < V ∧ 0 < S ∧ n ≤ 20 ∧
      c * V^2 ≤ S^3 ∧
      (S^3 = c * V^2 →
        n = 20 ∧ X.card = 12 ∧ (∀ x ∈ X, x ∉ hull (X.erase x)) ∧ EquilateralFaces P S) ∧
      (Regular P → S^3 = c * V^2) ∧
      (n < 20 → c * (1 + (3:ℝ)/800 * ((min (20-n) 2 : ℕ) : ℝ)) * V^2 < S^3) := by
  intro P hi
  refine ⟨surface_exists (X := X) hi,fun n S hs => ?_⟩
  obtain ⟨hv,hS,hn,_⟩ := surface_count (X := X) hi hx hs
  obtain ⟨hb,hf,hr,hg⟩ := sharp_inequality hx hi hs
  refine ⟨hv,hS,hn,hb,fun he => ?_,hr,hg⟩
  obtain ⟨h20,h12,het⟩ := hf he
  exact ⟨h20,h12,twenty_irredundant hx hi (h20 ▸ hs),het⟩

/-- The global rigidity implication is the only premise still used here. -/
theorem target_of_classification (hg : Classification) : Steiner.Target :=
  target_of_inputs scalar_input hg

end SteinerScalar

