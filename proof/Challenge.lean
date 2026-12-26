module

public import Mathlib.Analysis.Convex.KreinMilman
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Data.Set.Card

public section

open Set MeasureTheory
open scoped ENNReal
namespace SteinerPalomar

/-!
# The twelve-vertex isoperimetric problem in three dimensions

The model is the convex hull of the three cyclic placements of
(0, ±1, ±φ), with independent signs and φ = (1 + √5)/2.
The measure of a boundary is its normalized two-dimensional Euclidean Hausdorff
measure. Volume is the Euclidean volume measure in three dimensions.

The first result allows every compact convex competitor with at most twelve
extreme points. This includes each convex polyhedron of icosahedral type.
The other two results use finite generating sets and allow redundant points.
-/

/-- At each positive boundary area a regular icosahedron attains the maximum
volume. Equality is equivalent to congruence, including reflections. -/
theorem fixed_area (A : ℝ) (hA : 0 < A) :
    let F := EuclideanSpace ℝ (Fin 3)
    let I := {p : EuclideanSpace ℝ (Fin 3) | ∃ a b : ℝ,
      (a = 1 ∨ a = -1) ∧ (b = 1 ∨ b = -1) ∧
      let w := b * ((1 + Real.sqrt 5)/2)
      p = WithLp.toLp 2 ![0,a,w] ∨ p = WithLp.toLp 2 ![a,w,0] ∨ p = WithLp.toLp 2 ![w,0,a]}
    ∃ P : Set F, IsCompact P ∧ Convex ℝ P ∧ (interior P).Nonempty ∧
      (P.extremePoints ℝ).encard = 12 ∧
      (∃ (s : ℝ) (e : F ≃ᵢ F), 0 < s ∧ P = (fun x => e (s • x)) '' (convexHull ℝ I)) ∧
      (Measure.euclideanHausdorffMeasure 2) (frontier P) = ENNReal.ofReal A ∧
      volume P = ENNReal.ofReal (Real.sqrt (A^3/(1080*Real.sqrt 3/(7+3*Real.sqrt 5)))) ∧
      ∀ Q : Set F, IsCompact Q → Convex ℝ Q →
        (Q.extremePoints ℝ).encard ≤ 12 → (Measure.euclideanHausdorffMeasure 2) (frontier Q) = ENNReal.ofReal A →
        volume Q ≤ volume P ∧ (volume Q = volume P ↔ ∃ e : F ≃ᵢ F, Q = e '' P) := by
  sorry

/-- The sharp inequality and equality case for the hull of at most twelve points
of positive volume. Both measures are finite before conversion to real numbers. -/
theorem sharp (X : Finset (EuclideanSpace ℝ (Fin 3))) (hx : X.card ≤ 12)
    (hv : 0 < volume (convexHull ℝ (X : Set (EuclideanSpace ℝ (Fin 3))))) :
    let P := convexHull ℝ (X : Set (EuclideanSpace ℝ (Fin 3)))
    let V := volume.real P
    let A := (Measure.euclideanHausdorffMeasure 2).real (frontier P)
    let c := 1080 * Real.sqrt 3 / (7 + 3 * Real.sqrt 5)
    let I := {p : EuclideanSpace ℝ (Fin 3) | ∃ a b : ℝ,
      (a = 1 ∨ a = -1) ∧ (b = 1 ∨ b = -1) ∧
      let w := b * ((1 + Real.sqrt 5)/2)
      p = WithLp.toLp 2 ![0,a,w] ∨ p = WithLp.toLp 2 ![a,w,0] ∨ p = WithLp.toLp 2 ![w,0,a]}
    volume P < ∞ ∧ (Measure.euclideanHausdorffMeasure 2) (frontier P) < ∞ ∧ 0 < A ∧ c * V^2 ≤ A^3 ∧
      (A^3 = c * V^2 ↔ ∃ (s : ℝ) (e : EuclideanSpace ℝ (Fin 3) ≃ᵢ EuclideanSpace ℝ (Fin 3)),
        0 < s ∧ P = (fun x => e (s • x)) '' (convexHull ℝ I)) := by
  sorry

/-- At every positive volume there is a regular icosahedron minimizing boundary
area, uniquely up to Euclidean isometry, among hulls of at most twelve points. -/
theorem fixed_volume (V : ℝ) (hv : 0 < V) :
    let F := EuclideanSpace ℝ (Fin 3)
    let I := {p : EuclideanSpace ℝ (Fin 3) | ∃ a b : ℝ,
      (a = 1 ∨ a = -1) ∧ (b = 1 ∨ b = -1) ∧
      let w := b * ((1 + Real.sqrt 5)/2)
      p = WithLp.toLp 2 ![0,a,w] ∨ p = WithLp.toLp 2 ![a,w,0] ∨ p = WithLp.toLp 2 ![w,0,a]}
    let K := fun X : Finset F => convexHull ℝ (X : Set F)
    let A := fun P : Set F => Measure.euclideanHausdorffMeasure 2 (frontier P)
    ∃ X : Finset F, X.card = 12 ∧
      (∃ (s : ℝ) (e : F ≃ᵢ F), 0 < s ∧ K X = (fun x => e (s • x)) '' convexHull ℝ I) ∧
      volume.real (K X) = V ∧ A (K X) < ∞ ∧
      ∀ Y : Finset F, Y.card ≤ 12 → volume.real (K Y) = V →
        A (K X) ≤ A (K Y) ∧
        (A (K Y) = A (K X) ↔ ∃ e : F ≃ᵢ F, K Y = e '' K X) := by
  sorry

end SteinerPalomar
