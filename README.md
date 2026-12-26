# Steiner’s icosahedral conjecture in Lean

<img align="right" width="142" alt="Regular icosahedron in orthographic projection" src="docs/icosahedron.svg">

**At any prescribed positive surface area, the regular icosahedron uniquely maximizes volume up to Euclidean isometry among compact convex sets in three dimensions with at most twelve extreme points.**

Every convex polyhedron of icosahedral type has twelve vertices. The theorem allows any arrangement of faces and edges. It also gives the converse optimization result at fixed positive volume.

[Four-page proof guide](docs/Steiner-Twelve-Guide.pdf) · [Formal question](proof/HistoricQuestion.lean) · [Lean answer](proof/HistoricAnswer.lean) · [Rebuild results](verification/Steiner-Rebuild-Check.txt)

## The sharp inequality

For a three-dimensional convex hull of at most twelve points, let $S$ be its boundary area and $V$ its volume. Then

$$
S^3 \geq \frac{1080\sqrt{3}}{7+3\sqrt{5}}\,V^2.
$$

Equality holds exactly for regular icosahedra, allowing positive scaling and all Euclidean isometries. If the hull has fewer than twenty facets, the [formal result](proof/Steiner/Target.lean) gives a strictly stronger bound.

## Where to start

| Question | Source |
| --- | --- |
| How does this relate to Steiner’s problem? | [Historical sources and scope](proof/Review/Steiner-Scope-Review.md) |
| What does the theorem quantify over? | [Standalone Mathlib specification](proof/HistoricQuestion.lean) and [printed theorem](proof/Review/Statement.txt) |
| Why is the sum of facet areas the actual boundary area? | [Surface measure identity](proof/SteinerScopeAudit.lean#L115) |
| Where are the inequality and equality proved? | [Sharp bound and rigidity](proof/SteinerRigid/Target.lean#L61) and [proof outline](proof/README.md#how-the-proof-works) |
| How are the two optimization problems connected? | [Fixed volume](proof/SteinerRigid/Minimum.lean#L46), [fixed area](proof/SteinerScopeAudit.lean#L242) and [final theorem](proof/SteinerScopeAudit.lean#L292) |

The PDF explains the original fixed-volume proof. Its build instructions refer to the original source ZIP. Here the [Lean project](proof/) also includes the fixed-area theorem and its separate Mathlib-only question. Surface area in that question is two-dimensional Euclidean Hausdorff measure of the boundary.

## Verification

A separate Google Cloud Build worker rebuilt the project from source on 26 December 2026 in **43 minutes 30 seconds**. The [saved report](verification/verified.json) records a fresh Lean kernel replay and two newly generated exports. Both SHA-256 digests match the original exports.

| Export | Declarations | Lean 4.35.0 | Nanoda 0.4.19 |
| --- | ---: | --- | --- |
| Inequality, equality and fixed-volume minimum | 54,188 | [Passed](proof/EXPORT.txt) | [Passed](proof/NANODA.txt) |
| Fixed-area maximum and boundary area | 55,087 | [Passed](proof/Review/LeanExport.txt) | [Passed](proof/Review/Nanoda.txt) |

The exports share dependencies. Both allow only `propext`, `Classical.choice` and `Quot.sound`. Lean separately checked the [short answer](proof/Review/Answer.txt) to the standalone question. The [axiom audit](proof/AUDIT.txt) covers 908 declarations.

The table links to the original checker logs. The [comparison report](verification/Steiner-Rebuild-Check.txt) records the subsequent rebuild and the checks against the original proof files. Two fields, the Google Cloud project and build IDs, are omitted from the repository copy of the unsigned JSON. The JSON digest in the comparison report refers to the unredacted original.

## Reproduce the checks

Run these commands from the repository root on Linux with Python 3.9 or later. The offline check compares the working tree with the exact source archive, checks the recorded results and runs the coordinate tests. It does not run Lean.

```sh
python3 verification/check.py
```

For a clean source build, install Elan, Git and curl and allow network access for the pinned toolchain and dependencies. The [rebuild program](verification/rebuild/verify.py) uses Mathlib’s dependency cache, builds the project in a fresh directory, checks the supplemental theorems and runs both checkers on both exports.

```sh
python3 verification/check.py --rebuild
```

The runner leaves its logs, `report.json`, `Base.export` and `Scope.export` in the new `steiner-check-*` directory. Allow disk space for Lean, Mathlib, build products and about 811 MB of uncompressed exports. The [source snapshot](verification/rebuild/Steiner-Reviewed-Lean.zip) is the exact input to the recorded run. The offline check compares every file with [proof/](proof/) before launching the rebuild.

To compare existing exports without a build, put `Steiner.export` (or `Base.export`) and `Scope.export` in one directory and run `python3 verification/check.py --exports PATH_TO_DIRECTORY` with its path. This compares digests only.

For interactive work, open `proof/` in a Lean editor. Running `lake build` there builds the core `SteinerRigid` target. The full command above also checks the historical formulation and replays the exported proofs.

## Provenance

This is an AI-assisted formalization. The machine checks establish the formal statements. The historical interpretation and mathematical scope remain open to human review. No claim of priority is made here.

[Dependency versions, attribution and license notices](proof/THIRD_PARTY.md) · [Verification checksums](verification/SHA256SUMS)
