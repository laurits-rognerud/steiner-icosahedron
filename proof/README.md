# Steiner’s icosahedral conjecture in Lean

**At each prescribed positive boundary area, a regular icosahedron uniquely maximizes volume up to isometry among compact convex sets in three dimensions with at most twelve extreme points.** Every convex polyhedron of Steiner’s icosahedral type is included.

Start with the [independent question](HistoricQuestion.lean) and [historical and geometric review](Review/Steiner-Scope-Review.md). The question imports Mathlib alone. The [short answer](HistoricAnswer.lean) applies the [fixed-area theorem](SteinerScopeAudit.lean), which appears at the end of that file. [Statement.txt](Review/Statement.txt) shows what Lean checked. No facet list or geometric regularity constraint occurs on the competitor side.

## Reproduce the review

From this directory run the following in Bash, with Python 3 and Elan installed.

~~~sh
bash Review/replay.sh
~~~

For the quick exact coordinate and counterexample checks alone, use `python3 Review/check_geometry.py`. The full recipe builds dependencies and the original project, checks the three supplemental files and runs both kernels on the direct fixed-area theorem and three related results. See the [verification record](Review/Checks.txt), the [Lean output](Review/LeanExport.txt) and the [Nanoda output](Review/Nanoda.txt). The companion export archive can be checked directly with the pinned Lean toolchain.

The default Lake target remains the underlying theorem. All 208 original project modules are unchanged. The remaining sections and the older logs at the root refer to the underlying theorem, which has its own smaller export. The review checks and the larger fixed-area export are documented in Review.

## Underlying twelve-vertex theorem

**At any positive volume, the regular icosahedron uniquely minimizes surface area up to isometry among three-dimensional convex hulls of at most twelve points.**

The two entry points are [SteinerRigid.steiner](SteinerRigid/Target.lean), which proves the original [Steiner.Target](Steiner/Target.lean), and [SteinerRigid.fixed_volume](SteinerRigid/Minimum.lean), which constructs a minimizer at every positive volume and compares every competitor to it. The exact statements and axioms are in [RESULT.txt](RESULT.txt).

## Statement

Let $X$ be a finite set of at most twelve points in Euclidean three-space. Assume its convex hull $P$ has nonempty interior. Let $V$ be the ordinary three-dimensional volume of $P$, $S$ its surface area, and $n$ its number of maximal planar facets. Then $V,S>0$, $n\le 20$, and

$$
S^3\ge c V^2,\qquad c=\frac{1080\sqrt{3}}{7+3\sqrt{5}}.
$$

Equality holds exactly when $P$ is an isometric image of a positive dilation of the convex hull of the following points. Put $\varphi=(1+\sqrt{5})/2$. Take all three cyclic placements of $(0,\pm1,\pm\varphi)$, choosing the signs independently. The model has twelve vertices. At a prescribed volume the dilation is unique. The isometry may reverse orientation.

If $n<20$, the sharper bound is

$$
S^3>c\left(1+\frac{3}{800}\min(20-n,2)\right)V^2.
$$

For at most eleven input points, $n\le 18$ and [eleven_strict](SteinerScalar/Sharp.lean) gives the strict factor $1+3/400$ on the right. These factors concern the cubed-area ratio.

The definition [HasSurface](Steiner/Target.lean) uses an isometric chart of each supporting plane whose intersection with the hull has relative interior. It counts each such facet once, compares facets by their actual sets, and sums ordinary planar Lebesgue areas in the charts. [Surface](SteinerCount/Surface.lean) proves that a listing exists and that every valid listing gives the same count and area. The hypotheses allow redundant points and impose no incidence pattern.

## How the proof works

1. [Count the facets](Hull.md). Obtain the exposed supporting planes directly from the finite hull. If $D$ facets are nontriangular, the count gives $n+D\le 2(|X|-2)\le20$. Translate an interior point to the origin and scale the surface area to one.
2. [Move the planes](SteinerVolume/Comparison.lean). The volume variation and Brunn–Minkowski estimates control a comparison polyhedron with the same normals. The argument uses its attained supports, including when a requested plane does not touch it. [The facet comparison](Sections.md) bounds each section by an envelope formed from the original neighbors.
3. [Control the area spread](Spread.md). Under the hypothesis that the strict improvement fails, every normalized facet area lies below $5/36$. [Radial integration](Radial.md) and [the planar triangle theorem](Triangles.md) turn the volume deficit into a sum of terms for disks and equilateral triangles.
4. [Choose and certify the offsets](Scalar.md). A finite-dimensional fixed-point argument supplies a simultaneous choice. The scalar estimates cover the required domain by exact inequalities. A cubic estimate around the clipping transition and a sign test for a quadratic form isolate the equality case. The checks use integer and rational arithmetic inside Lean. There are 25 outer rectangles, 38 one-dimensional subintervals and 161 central rectangles. These counts belong to the scalar proof. No statistical sample enters the theorem.
5. [Recover the global shape](SteinerRigid/Target.lean). Equality fixes the comparison body, the common scale of the faces, and the edge moves described below. This proves the equality implication using stronger information than the list of face shapes. The standalone proposition called Classification in the earlier [reduction](SteinerCount/Target.lean) is unnecessary.
6. [Realize the minimum](SteinerRigid/Attain.lean). The directional support bound puts an open ball inside the model. Its volume is positive. Scale it by the cube root of the ratio of the requested volume to the model volume. [The final theorem](SteinerRigid/Minimum.lean) uses volume preservation under isometries to remove the remaining scale freedom.

## Why equality determines all twelve points

Use the normalized input hull and let $n_i$ denote its outward unit normals. Write $r=(3-\sqrt5)/2$, $R=\sqrt{1+4r^2}$, $V_0=20\sqrt3\,r^2$ and $k=\sqrt{3V_0}$. The [equality data](SteinerTriangle/Conclusion.lean) give a comparison body $Q$ with supports one, inside the closed ball of radius $R$ about the origin. Its $i$-th face is the image of the original face under $p\mapsto u_i+kp$ for some vector $u_i$. The comparison face is a centered equilateral triangle of inradius $r$.

**Find a neighbor.** Let $x,y,z$ be the three corners of a comparison face. They have norm $R$ and $x+y+z=3n_i$. The comparison face equals its envelope from the original sides. If no original side constraint were tight at both $x$ and $y$, all would be strict at their midpoint. Moving the midpoint a little outward in the plane would stay in the envelope and leave the triangle. Thus [neighbor](SteinerRigid/Neighbor.lean) supplies a second face $j$ at both endpoints, with an edge in the original system too.

**Fix the adjacent corner.** The incircle of the first face implies $(1+r^2)\langle n_i,n_j\rangle\le1-r^2$. Since both endpoints have support one on both planes, the squared norm of $(1+r^2)(n_i+n_j)-(x+y)$ is at most zero. Using $1+r^2=3r$ gives [the opposite vertex on face $j$](SteinerRigid/Flip.lean),

$$
z'=3n_j-x-y=(1-r)(x+y)-z.
$$

**Make translations agree.** Let $d=u_i-u_j$. A point on the original common edge shows that the preimage of $x$ in face $i$ also attains the original support of face $j$. The argument works in both directions. Thus $x+d$ and $x-d$ both belong to $Q$. Adding the two squared norm inequalities gives $2R^2+2\|d\|^2\le 2R^2$, so [the translations agree](SteinerRigid/Translate.lean).

**Exhaust the input.** Three [orthogonal reflections](SteinerRigid/Align.lean) align one face with a scaled model triangle. In the order below, each move uses the displayed common edge and replaces the old opposite point. The labels refer to the [coordinate list](SteinerRigid/Place.lean).

| Shared edge | Old opposite point | New point |
| --- | --- | --- |
| AB | C | H |
| BC | A | I |
| CA | B | G |
| BH | A | D |
| HA | B | F |
| CI | B | E |
| HD | B | L |
| IE | C | J |
| EJ | I | K |

[The nine identities](SteinerRigid/Moves.lean) use $\varphi^2=\varphi+1$. Each move retains the same translation and scale. A point of norm $R$ on a comparison face must come from an original generator. Otherwise the entire finite generating set on that face, hence its convex hull, would lie strictly on the inner side of the tangent plane to the ball at the point. [Walk](SteinerRigid/Walk.lean) proves this statement. The moves therefore give [all twelve model points](SteinerRigid/Twelve.lean) in the transformed input. They are distinct, and the input has at most twelve elements. [Congruent](SteinerRigid/Congruent.lean) undoes the normalization.

## Reproduce the formal checks

Use Elan and Python 3 in the extracted project directory. Lean and Mathlib are pinned to 4.35.0. The first dependency download requires network access unless cached.

~~~sh
sha256sum -c SHA256SUMS
lake exe cache get
lake build
lake env lean scripts/Result.lean
python3 scripts/check.py
lake env lean scripts/Interface.lean
lake env lean scripts/Counts.lean
LEAN_NUM_THREADS=1 lake env leanchecker --fresh --verbose SteinerRigid
~~~

For a small entry point after building, put these lines in a new Lean file in the project directory and use `lake env lean` on it.

~~~lean
import SteinerRigid

example : Steiner.Target := SteinerRigid.steiner
#print axioms SteinerRigid.steiner
#check SteinerRigid.fixed_volume
#print axioms SteinerRigid.fixed_volume
~~~

The internal Lake package name remains `steinerscalar`. The default build target is `SteinerRigid`. The archive includes the Lean sources, pinned manifest, check scripts, and results. Dependencies are described in [THIRD_PARTY.md](THIRD_PARTY.md).

[BUILD.txt](BUILD.txt) documents the build. [AUDIT.txt](AUDIT.txt) covers 908 declarations. Both final theorems depend only on `propext`, `Classical.choice`, and `Quot.sound`. [INTERFACE.txt](INTERFACE.txt) displays intermediate definitions and statements. [REPLAY.txt](REPLAY.txt) records the per-module replay for 208 local modules, including the earlier results for 193 unchanged sources. The original target and constants match the starter archive byte for byte. A separate source rebuild with an empty project build directory and the same dependency cache produced matching binaries for all 208 local modules on the build machine, with byte-identical statements and axiom audit.

The full `--fresh` check also passed. It starts with an empty kernel environment and replays the safe, total declarations of the imported environment, including dependencies. The per-module check and this additional replay use the same Lean kernel. The fresh replay took about 19 minutes on the build machine.

The optional companion SteinerTwelveProof.lean collects the fourteen implementation files in SteinerRigid in dependency order. It imports SteinerScalar. To check it, place it in the built project directory and run `lake env lean SteinerTwelveProof.lean`. In one Lean session use either the companion or the SteinerRigid import because both declare the same names. The ZIP already contains the modular version of the complete proof.

## Check the exported proofs with a second kernel

Nanoda 0.4.19 checked 54,188 declarations, covering both final theorems and their transitive dependencies. Lean also accepted the same export. The [checker record](EXPORT.txt) gives both exit codes. The [Nanoda report](NANODA.txt) displays the target, the two theorem types and the three allowed axioms. The [configuration](scripts/nanoda.json) rejects every other axiom. In the printout, underscores hide checked proof bodies because the pretty printer has proofs disabled. The export contains the bodies.

~~~sh
ulimit -s 65536
lake env leanexport SteinerRigid -- SteinerRigid.steiner SteinerRigid.fixed_volume > Steiner.export
lake env nanoda_bin scripts/nanoda.json < Steiner.export
lake env leanchecker --from-export Steiner.export
~~~

These commands use Bash on Linux, with a 64 MiB stack limit. The export is 400,605,425 bytes, with SHA-256 digest `b29dbf93680bfd903d5680c35aa5250deefd4322357033ff263185a61814f258`. The separate proof export archive contains this file if you prefer to check the elaborated terms directly.

This work was produced with AI assistance. The two type checkers provide machine verification. A mathematical reviewer can assess the correspondence of the formal statement to the intended problem and reproduce the checks on a separate machine.
