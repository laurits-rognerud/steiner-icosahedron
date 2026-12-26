# Steiner’s icosahedral conjecture in Lean

At every positive surface area, the regular icosahedron uniquely maximizes volume up to Euclidean isometry among compact convex sets in three dimensions with at most twelve extreme points. The proof and Lean formalization are AI-generated, human-directed and unrefereed.

The `palomar` branch contains a Lean module port of [v1.0.0](https://github.com/laurits-rognerud/steiner-icosahedron/releases/tag/v1.0.0). It has 217 Lean files, including two new comparison modules. The [Palomar preflight](https://github.com/laurits-rognerud/steiner-icosahedron/actions/workflows/palomar.yml?query=branch%3Apalomar) tests each pushed commit. A passing run establishes mechanical verification for that commit. Registry review and registration are separate steps.

[Statement](proof/Challenge.lean) · [Proof](proof/Solution.lean) · [Four-page guide](docs/Steiner-Twelve-Guide.pdf) · [Proof outline](proof/README.md) · [Historical scope](docs/history.md) · [Migration audit](verification/README.md)

## What Comparator checks

[Challenge.lean](proof/Challenge.lean) imports only Mathlib. Its three deliberate `sorry` placeholders specify the questions. [Solution.lean](proof/Solution.lean) supplies the proofs in a separate module without importing the challenge. The [configuration](proof/comparator.json) permits only `propext`, `Classical.choice` and `Quot.sound`.

| Declaration in the two modules | Claim | Proof used |
| --- | --- | --- |
| [SteinerPalomar.fixed_area](proof/Challenge.lean#L29) | Maximum at each positive area, with existence and uniqueness | [SteinerScope.original](proof/SteinerScopeAudit.lean#L296) |
| [SteinerPalomar.sharp](proof/Challenge.lean#L47) | Sharp inequality and full equality case | [SteinerBoundary.sharp](proof/SteinerScopeAudit.lean#L137) |
| [SteinerPalomar.fixed_volume](proof/Challenge.lean#L64) | Minimum at each positive volume, with existence and uniqueness | [SteinerBoundary.minimum](proof/SteinerScopeAudit.lean#L161) |

For a positive-volume convex hull of at most twelve points, write $S$ for the normalized two-dimensional Euclidean Hausdorff measure of its boundary and $V$ for volume. The inequality is

$$
S^3 \geq \frac{1080\sqrt{3}}{7+3\sqrt{5}} \cdot V^2.
$$

Equality holds exactly for positive dilations and Euclidean isometric images of the convex hull of the twelve model points in the statement. Reflections are allowed. Every convex polyhedron of icosahedral type falls within the vertex bound. A bound of twenty faces alone would allow other competitors.

[Steiner.Target](proof/Steiner/Target.lean) states the underlying facet-area theorem. [SteinerScope.well_defined](proof/SteinerScopeAudit.lean#L229) connects the facet sum with boundary measure. The strict improvement for fewer than twenty facets belongs to the underlying theorem and is outside the three comparison targets.

## Reproduce the checks

Run the commands below on Linux with Git, Python 3, Elan, and bubblewrap with working namespaces. Lean and Mathlib are pinned to 4.35.0. The [replay script](proof/Review/replay.sh) fetches dependency caches, builds the project, audits axioms, replays the application modules and invokes Lean Comparator with Nanoda.

```sh
git clone --branch palomar --single-branch https://github.com/laurits-rognerud/steiner-icosahedron.git
cd steiner-icosahedron
git rev-parse HEAD
python3 verification/check.py --rebuild
```

For the offline comparison against the archived sources and the exact geometry checks, run `python3 verification/check.py` without `--rebuild`. This does not run Lean. The [v1.0.0 reproduction instructions](https://github.com/laurits-rognerud/steiner-icosahedron/tree/v1.0.0#reproduce-the-checks) apply to the original snapshot.

## Provenance and licence

Laurits Nitter Rognerud directed the project and is responsible for the release. OpenAI GPT-6.3 Astra developed the proof and Lean formalization, generated the scalar certificates and ran verification checks. Anthropic Claude Opus 5.6 contributed to the mathematical investigation and checked the exported proof. Google Gemini (Neon) reviewed the formal statements, including the definitions of surface area and equality. These model reviews do not constitute human peer review.

The [formalization record](proof/formalization.yaml) gives the mathematical sources, scope and production history.

This project is licensed under the [Apache License, Version 2.0](LICENSE). See [third-party notices](proof/THIRD_PARTY.md) for the incorporated work by Jonathan Ho and the pinned dependencies.
