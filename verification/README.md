# Verification records

## Module migration

[check.py](check.py) checks the SHA-256 manifests and compares all 215 original Lean files against the exact v1.0.0 [source archive](rebuild/Steiner-Reviewed-Lean.zip). Its `port` function specifies the edits and requires byte-for-byte agreement after applying them. The Lean and Mathlib pins are unchanged. The two additional Lean files are [Challenge](../proof/Challenge.lean) and [Solution](../proof/Solution.lean).

The port adds `module` headers, public imports, public sections, exposed definitions where needed and modification notices on the three files derived from Jonathan Ho's work. Four files need further changes.

| File | Change |
| --- | --- |
| [SteinerVolume/Frame.lean](../proof/SteinerVolume/Frame.lean) | Expose `baseFrame` and `axis` so the public rotation can use them. |
| [SteinerTriangle/Flat.lean](../proof/SteinerTriangle/Flat.lean) | In `level_zero`, supply the additive Haar measure instance for planar volume using `Measure.volume_eq_prod`. |
| [SteinerScalar/Line.lean](../proof/SteinerScalar/Line.lean) | Import the Mathlib derivative rule for the square root explicitly. |
| [scripts/Counts.lean](../proof/scripts/Counts.lean) | Add a meta import to evaluate the two diagnostic counts. This script is outside the proof. |

From the checkout root, `python3 verification/check.py` audits the files and tests the exact geometry. Add `--rebuild` for the Linux build and sandboxed Comparator recipe. This requires bubblewrap with working Linux namespaces.

## Local checks before publication

The [run record](local/RESULT.txt) describes the module build, exports, separate checks and a negative control. The local machine could not launch Comparator’s kernel subprocesses under bubblewrap. The [combined invocation](local/comparator-full.txt) failed during sandbox setup. Lean’s [comparison routines](local/compare-compiled.txt), [default kernel](local/leanchecker-full.txt), [strict replay](local/strict-full.txt), [Nanoda](local/nanoda-full.txt) and [con-ron](local/con-ron-full.txt) were run separately on the same export. These runs do not constitute Palomar review, registration or human peer review.

[formalization.yaml](../proof/formalization.yaml) names Laurits Nitter Rognerud as human director and responsible maintainer. The [repository licence](../LICENSE) is Apache-2.0. The [workflow](../.github/workflows/palomar.yml) calls Palomar’s pinned full verifier. For a given commit, use its GitHub Actions report to check the outcome. The original local logs below predate the public workflow and the licence decision.

## Original v1.0.0 records

The Google Cloud [record](verified.json), [rebuild report](Steiner-Rebuild-Check.txt), [public export checksum](Steiner-Proof-Export.zip.sha256), `rebuild/` directory, and the text logs under `proof/` all describe the [original release](https://github.com/laurits-rognerud/steiner-icosahedron/releases/tag/v1.0.0). Its count of 251 files includes 215 Lean sources. Use the original release to reproduce that run. The optional `--exports` argument to `check.py` is for the original Base and Scope exports only.
