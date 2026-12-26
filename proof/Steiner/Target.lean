module

public import Steiner.Constants
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.Convex.Hull

@[expose] public section

/-! Proposed mathematical specification, open for review.
    Target is a proposition. There is no declaration here of a proof of it. -/

namespace Steiner
open MeasureTheory

abbrev Plane := EuclideanSpace ℝ (Fin 2)
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- Each chart parametrizes a supporting plane by a Euclidean isometry.
    Requiring planar interior rules out support along just a point or edge. -/
def FacetChart (P : Set Space) (f : Plane → Space) : Prop :=
  Isometry f ∧ (interior (f ⁻¹' P)).Nonempty ∧
    ∃ (n : Space) (h : ℝ), ‖n‖ = 1 ∧
      (∀ x ∈ P, inner ℝ n x ≤ h) ∧
      Set.range f = {x | inner ℝ n x = h}

/-- The list covers all maximal planar facets with no repetitions.
    Equality is tested on the actual face sets rather than the charts. -/
def HasSurface (P : Set Space) (n : ℕ) (S : ℝ) : Prop :=
  ∃ f : Fin n → Plane → Space,
    (∀ i, FacetChart P (f i)) ∧
    Function.Injective (fun i => P ∩ Set.range (f i)) ∧
    (∀ g, FacetChart P g → ∃ i, P ∩ Set.range g = P ∩ Set.range (f i)) ∧
    S = ∑ i, volume.real ((f i) ⁻¹' P)

noncomputable def xyz (x y z : ℝ) : Space := WithLp.toLp 2 ![x,y,z]

/-- Three cyclic placements of (0, ±1, ±φ) with independent signs. -/
def icoVertices : Set Space :=
  { x | ∃ u v : ℝ, (u = 1 ∨ u = -1) ∧ (v = 1 ∨ v = -1) ∧
     let w := v * ((1 + Real.sqrt 5)/2)
     (x = xyz 0 u w ∨ x = xyz u w 0 ∨ x = xyz w 0 u) }

def Regular (P : Set Space) : Prop :=
  ∃ (s : ℝ) (e : Space ≃ᵢ Space), 0 < s ∧
    P = (fun x => e (s • x)) '' (convexHull ℝ icoVertices)

/-- The inequality, uniqueness and stronger bounds for missing facets.
    Quantifying over generating points permits redundant points. -/
def Target : Prop :=
  ∀ X : Finset Space, X.card ≤ 12 →
    let P := convexHull ℝ (X : Set Space)
    (interior P).Nonempty →
    (∃ n S, HasSurface P n S) ∧
    ∀ n S, HasSurface P n S →
      let V := volume.real P
      0 < V ∧ 0 < S ∧ n ≤ 20 ∧
      c * V^2 ≤ S^3 ∧
      (S^3 = c * V^2 ↔ Regular P) ∧
      (n < 20 → c * (1 + (3:ℝ)/800 * ((min (20-n) 2 : ℕ) : ℝ)) * V^2 < S^3)

end Steiner
