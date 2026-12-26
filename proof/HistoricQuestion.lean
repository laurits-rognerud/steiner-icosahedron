module

public import Mathlib.Analysis.Convex.KreinMilman
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Data.Set.Card

@[expose] public section

/-!
This specification imports Mathlib alone. The number of actual vertices is
written using finiteness and natural cardinality. The area is intrinsically
defined. The competitor's area is compared directly to the witness's area.
-/

open MeasureTheory

def IcosahedralQuestion : Prop :=
  let E := EuclideanSpace ℝ (Fin 3)
  let φ := (1 + Real.sqrt 5) / 2
  let corners : Set E := {p | ∃ u v : ℝ,
    (u = 1 ∨ u = -1) ∧ (v = 1 ∨ v = -1) ∧
      (p = !₂[0, u, v*φ] ∨ p = !₂[u, v*φ, 0] ∨ p = !₂[v*φ, 0, u])}
  let area := fun K : Set E => Measure.euclideanHausdorffMeasure 2 (frontier K)
  ∀ a : ℝ, 0 < a →
    ∃ P : Set E,
      IsCompact P ∧ Convex ℝ P ∧ (interior P).Nonempty ∧
      (Set.extremePoints ℝ P).Finite ∧ (Set.extremePoints ℝ P).ncard = 12 ∧
      (∃ r : ℝ, ∃ f : E ≃ᵢ E, 0 < r ∧ P = (fun x => f (r • x)) '' convexHull ℝ corners) ∧
      area P = ENNReal.ofReal a ∧ 0 < volume P ∧ volume P < ⊤ ∧
      ∀ Q : Set E, IsCompact Q → Convex ℝ Q →
        (Set.extremePoints ℝ Q).Finite → (Set.extremePoints ℝ Q).ncard ≤ 12 →
        area Q = area P →
        volume Q ≤ volume P ∧ (volume Q = volume P ↔ ∃ f : E ≃ᵢ E, Q = f '' P)
