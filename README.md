# Steiner’s icosahedral conjecture in Lean

**For every positive surface area, a regular icosahedron uniquely maximizes volume up to Euclidean isometry among compact convex sets in three dimensions with at most twelve extreme points.**

The proof and Lean formalization are AI-generated and human-directed. The work is unrefereed.

**Prior work.** As of 26 December 2026, the author knows of no earlier proof of the twelve-vertex inequality. [L. Fejes Tóth (1950), p. 23](https://doi.org/10.4153/CJM-1950-003-x) proposed a general vertex bound and singled out the twelve-vertex case. [Oleg Musin’s survey, §5.1, p. 7](https://arxiv.org/pdf/1604.02776v6#page=7) listed Steiner’s fixed-type icosahedral problem as open in 2017. [Dániel Bezdek (2007)](https://doi.org/10.55016/ojs/cdm.v2i1.61917) proved optimality among generalized deltahedra, whose faces must admit edge-to-edge tilings by congruent equilateral triangles. The theorem here imposes no such condition.

**Contributions.** Laurits Nitter Rognerud directed the project and is responsible for the release. OpenAI GPT-6.3 Astra developed the proof and Lean formalization, generated the scalar certificates and ran verification checks. Anthropic Claude Opus 5.6 contributed to the mathematical investigation and checked the exported proof. Google Gemini (Neon) reviewed the formal statements, including the definitions of surface area and equality. These model reviews do not constitute human peer review.

[Four-page proof guide](docs/Steiner-Twelve-Guide.pdf) · [Historical scope](docs/history.md) · [Reproduction commands](#reproduce-the-checks) · [Verification record](verification/Steiner-Rebuild-Check.txt) · [Proof export](https://github.com/laurits-rognerud/steiner-icosahedron/releases/tag/v1.0.0)

For a full-dimensional convex hull of at most twelve points, let $S$ denote boundary area and $V$ volume. Then

$$
S^3 \geq \frac{1080\sqrt{3}}{7+3\sqrt{5}} \cdot V^2.
$$

Equality holds exactly for regular icosahedra. The [fixed-volume theorem](proof/SteinerRigid/Minimum.lean#L46) gives the equivalent minimum-area result. Every convex polyhedron of icosahedral type has twelve vertices. A limit of twenty faces alone would allow other competitors.

## Fixed-area question

[HistoricQuestion.lean](proof/HistoricQuestion.lean) imports only Mathlib. It counts extreme points and measures the boundary directly. The quantifier over competitors includes sets of zero volume.

```lean
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Geometry.Euclidean.Volume.Measure
import Mathlib.Analysis.Convex.Measure
import Mathlib.Data.Set.Card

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
```

[HistoricAnswer.lean](proof/HistoricAnswer.lean) proves this proposition from [SteinerScope.original](proof/SteinerScopeAudit.lean#L292). See the [printed statement and axioms](proof/Review/Statement.txt).

## Underlying inequality and equality case

[SteinerRigid.steiner](proof/SteinerRigid/Target.lean#L61) proves [Steiner.Target](proof/Steiner/Target.lean). The constant is from [Steiner.Constants](proof/Steiner/Constants.lean). The variable `n` counts maximal planar facets.

```lean
noncomputable def c : ℝ := 1080*Real.sqrt 3/(7+3*Real.sqrt 5)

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
```

<details>
<summary>Complete Steiner/Target.lean, including FacetChart, HasSurface and Regular</summary>

```lean
import Steiner.Constants
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Convex.Hull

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
```

</details>

[SteinerScope.well_defined](proof/SteinerScopeAudit.lean#L225) proves existence and uniqueness of the count and area. [SteinerBoundary.surface_eq](proof/SteinerScopeAudit.lean#L115) identifies the sum with the two-dimensional Euclidean Hausdorff measure of the boundary. In the excerpts below, `E` is Euclidean three-space and `hull X` is the convex hull of the finite set `X`. The theorem signatures omit proof bodies.

```lean
def eligible (P : Set E) : Prop :=
  IsCompact P ∧ Convex ℝ P ∧ (interior P).Nonempty ∧
    (P.extremePoints ℝ).encard ≤ 12

theorem well_defined {P : Set E} (h : eligible P) :
    ∃ m S, HasSurface P m S ∧ 0 < S ∧
      ∀ n T, HasSurface P n T → n = m ∧ T = S
```

```lean
variable {X : Finset E} {m : ℕ} {S : ℝ}

theorem surface_eq (hi : (interior (hull X)).Nonempty) (hs : Steiner.HasSurface (hull X) m S) :
    μHE[2] (frontier (hull X)) < ∞ ∧ (μHE[2]).real (frontier (hull X)) = S
```

<details>
<summary>SteinerBoundary.sharp and SteinerBoundary.minimum</summary>

```lean
theorem sharp (X : Finset (EuclideanSpace ℝ (Fin 3))) (hx : X.card ≤ 12)
    (hv : 0 < volume (convexHull ℝ (X : Set (EuclideanSpace ℝ (Fin 3))))) :
    let P := convexHull ℝ (X : Set (EuclideanSpace ℝ (Fin 3)))
    let V := volume.real P
    let A := (μHE[2]).real (frontier P)
    let c := 1080 * Real.sqrt 3 / (7 + 3 * Real.sqrt 5)
    let I := {p : EuclideanSpace ℝ (Fin 3) | ∃ a b : ℝ,
      (a = 1 ∨ a = -1) ∧ (b = 1 ∨ b = -1) ∧
      let w := b * ((1 + Real.sqrt 5)/2)
      p = WithLp.toLp 2 ![0,a,w] ∨ p = WithLp.toLp 2 ![a,w,0] ∨ p = WithLp.toLp 2 ![w,0,a]}
    volume P < ∞ ∧ μHE[2] (frontier P) < ∞ ∧ 0 < A ∧ c * V^2 ≤ A^3 ∧
      (A^3 = c * V^2 ↔ ∃ (s : ℝ) (e : EuclideanSpace ℝ (Fin 3) ≃ᵢ EuclideanSpace ℝ (Fin 3)),
        0 < s ∧ P = (fun x => e (s • x)) '' (convexHull ℝ I))

theorem minimum (V : ℝ) (hv : 0 < V) :
    ∃ X : Finset E, X.card = 12 ∧ Steiner.Regular (hull X) ∧ volume.real (hull X) = V ∧
      μHE[2] (frontier (hull X)) < ∞ ∧
      ∀ Y : Finset E, Y.card ≤ 12 → volume.real (hull Y) = V →
        μHE[2] (frontier (hull X)) ≤ μHE[2] (frontier (hull Y)) ∧
        (μHE[2] (frontier (hull Y)) = μHE[2] (frontier (hull X)) ↔
          ∃ e : E ≃ᵢ E, hull Y = e '' hull X)
```

</details>

<details>
<summary>SteinerScope.original at prescribed boundary area</summary>

```lean
theorem original (A : ℝ) (hA : 0 < A) :
    let F := EuclideanSpace ℝ (Fin 3)
    let I := {p : EuclideanSpace ℝ (Fin 3) | ∃ a b : ℝ,
      (a = 1 ∨ a = -1) ∧ (b = 1 ∨ b = -1) ∧
      let w := b * ((1 + Real.sqrt 5)/2)
      p = WithLp.toLp 2 ![0,a,w] ∨ p = WithLp.toLp 2 ![a,w,0] ∨ p = WithLp.toLp 2 ![w,0,a]}
    ∃ P : Set F, IsCompact P ∧ Convex ℝ P ∧ (interior P).Nonempty ∧
      (P.extremePoints ℝ).encard = 12 ∧
      (∃ (s : ℝ) (e : F ≃ᵢ F), 0 < s ∧ P = (fun x => e (s • x)) '' (convexHull ℝ I)) ∧
      μHE[2] (frontier P) = ENNReal.ofReal A ∧
      volume P = ENNReal.ofReal (Real.sqrt (A^3/(1080*Real.sqrt 3/(7+3*Real.sqrt 5)))) ∧
      ∀ Q : Set F, IsCompact Q → Convex ℝ Q →
        (Q.extremePoints ℝ).encard ≤ 12 → μHE[2] (frontier Q) = ENNReal.ofReal A →
        volume Q ≤ volume P ∧ (volume Q = volume P ↔ ∃ e : F ≃ᵢ F, Q = e '' P)
```

</details>

<details>
<summary>Additional SteinerBoundary signatures for the facet decomposition and interior</summary>

```lean
theorem boundary_eq (h : Original n b) :
    frontier (body n b) = ⋃ i, panel n b i

theorem panel_measure (h : Original n b) (i : ι) :
    μHE[2] (panel n b i) = volume (face n b i)

theorem panel_ae (h : Original n b) {i j : ι} (hij : i ≠ j) :
    AEDisjoint μHE[2] (panel n b i) (panel n b j)

theorem boundary_measure (h : Original n b) :
    μHE[2] (frontier (body n b)) = ∑ i, volume (face n b i)

theorem interior_of_positive (hv : 0 < volume (hull X)) : (interior (hull X)).Nonempty
```

</details>

## Source and verification

The [Palomar branch](https://github.com/laurits-rognerud/steiner-icosahedron/tree/palomar) contains the module migration. On 26 December 2026 the [full mechanical preflight](https://github.com/laurits-rognerud/steiner-icosahedron/actions/runs/51956279639) passed for [commit `0102a20`](https://github.com/laurits-rognerud/steiner-icosahedron/tree/0102a20b659a5cf5248231ec3b1775927d443d69). Comparator checked all three [statements](https://github.com/laurits-rognerud/steiner-icosahedron/blob/0102a20b659a5cf5248231ec3b1775927d443d69/proof/Challenge.lean). Lean, con-ron and Nanoda accepted the solution. The [mechanical report](verification/palomar-preflight.json) records no warnings or errors. Registry review and registration are separate steps.

The following checks apply to the [original v1.0.0 release](https://github.com/laurits-rognerud/steiner-icosahedron/releases/tag/v1.0.0).

The [reviewed source archive](verification/rebuild/Steiner-Reviewed-Lean.zip) has SHA-256 `94767fd3bbe5353d92010e720d16e46c0a6976145eeeef779e64b46d3e7eead3`. Its contents match [proof/](proof/) byte for byte. The [manifest](proof/SHA256SUMS) lists **251 files**, including **215 Lean files**. These comprise 208 project modules, three supplemental files and four Lean scripts. The manifest itself is the 252nd archive entry.

The [Google Cloud Build report](verification/verified.json) records a clean source rebuild on 26 December 2026, a fresh kernel replay of `SteinerRigid` and two regenerated exports. Both exported files match their reference SHA-256 digests. The report is unsigned. The project and build identifiers have been removed. The [comparison record](verification/Steiner-Rebuild-Check.txt) includes the original report digest.

| Export | Declarations | Lean 4.35.0 | Nanoda 0.4.19 |
| --- | ---: | --- | --- |
| Inequality, equality and fixed-volume minimum | 54,188 | [Log](proof/EXPORT.txt) | [Log](proof/NANODA.txt) |
| Fixed-area maximum, boundary measure and uniqueness of facet data | 55,087 | [Log](proof/Review/LeanExport.txt) | [Log](proof/Review/Nanoda.txt) |

The logs are from the original checks. The exports share dependencies. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. Lean separately checked the [answer to the standalone question](proof/Review/Answer.txt). The [project audit](proof/AUDIT.txt) covers 908 declarations.

## Reproduce the checks

From a Linux shell with Git, curl, Python 3.9 or later and Elan installed, run the following to reproduce the full check. The first build needs network access for the pinned toolchain and dependencies.

```sh
git clone --branch v1.0.0 https://github.com/laurits-rognerud/steiner-icosahedron.git
cd steiner-icosahedron
python3 verification/check.py --rebuild
```

The [runner](verification/rebuild/verify.py) starts in a fresh directory, uses Mathlib’s dependency cache, builds the project, checks the three supplemental files and replays both exports with Lean and Nanoda. The new `steiner-check-*` directory contains logs, `report.json`, `Base.export` and `Scope.export`. The two uncompressed exports require about 811 MB in addition to the toolchain, dependencies and build products.

For an offline comparison from the repository root, run `python3 verification/check.py`. This checks the archive, source files, records and coordinate calculations. It does not run Lean. To compare both raw exports, add `--exports PATH_TO_DIRECTORY`.

For interactive work, the following commands run from the repository root. The default Lake target builds `SteinerRigid`. The last command checks the supplemental statements and replays the scope export.

```sh
cd proof
lake exe cache get
lake build
lake env lean scripts/Result.lean
python3 scripts/check.py
LEAN_NUM_THREADS=1 lake env leanchecker --fresh --verbose SteinerRigid
bash Review/replay.sh
```

## Standalone proof export

[Steiner-Proof-Export.zip](https://github.com/laurits-rognerud/steiner-icosahedron/releases/download/v1.0.0/Steiner-Proof-Export.zip) contains the proof terms for `SteinerRigid.steiner` and `SteinerRigid.fixed_volume` and their dependencies. Its [SHA-256](verification/Steiner-Proof-Export.zip.sha256) is `4ab18475215f189b6cc6c60349dc309c3b2d70cd86f642e4854f17b1ccfe37c4`. The full rebuild above also generates the separate scope export.

To replay the released export without downloading Mathlib, use the following from the repository root with unzip and the Lean 4.35.0 toolchain on the path.

```sh
curl -fL -o Steiner-Proof-Export.zip https://github.com/laurits-rognerud/steiner-icosahedron/releases/download/v1.0.0/Steiner-Proof-Export.zip
sha256sum -c verification/Steiner-Proof-Export.zip.sha256
unzip -q Steiner-Proof-Export.zip
cd Steiner-Proof-Export
sha256sum -c SHA256SUMS
ulimit -s 65536
LEAN_NUM_THREADS=1 leanchecker --from-export Steiner.export
nanoda_bin nanoda.json < Steiner.export
```

The guide describes the fixed-volume proof. Its source ZIP instructions refer to the earlier core project. The [proof outline](proof/README.md#how-the-proof-works), [supplementary review](proof/Review/Steiner-Scope-Review.md) and [replay script](proof/Review/replay.sh) are preserved in the verified snapshot.

[Dependency versions, attribution and license notices](proof/THIRD_PARTY.md) · [Verification checksums](verification/SHA256SUMS)

## Licence

This project is licensed under the [Apache License, Version 2.0](LICENSE). See [third-party notices](proof/THIRD_PARTY.md) for the incorporated work by Jonathan Ho and the pinned dependencies.
