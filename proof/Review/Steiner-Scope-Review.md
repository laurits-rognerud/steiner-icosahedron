# Does the Lean theorem settle Steiner’s icosahedral conjecture?

> This report records v1.0.0. The old file counts, commands and export digests apply to that release. For the module port see the [current audit](../../verification/README.md).

**Yes, under Steiner’s own definition of the comparison class.** The fixed-area theorem covers every convex polyhedron of icosahedral type. In fact it covers every compact convex set in Euclidean three-space with at most twelve extreme points, regardless of its face structure. It constructs an extremizer at each positive area and proves uniqueness up to Euclidean isometry.

Three AI reviewers worked separately on the historical sources, the geometric definitions and possible counterexamples. This report combines their findings with a new Lean proof connecting the existing project to a direct statement. All three reviews used the same model family. They supply neither human peer review nor an independent proof of the underlying sharp inequality. No priority claim is made here.

## What Steiner asked

In §64 II of the second memoir, Steiner asks about a convex polyhedron of prescribed kind and surface area. He then names the regular dodecahedron and icosahedron separately, each a volume maximizer within its own kind. The icosahedral part is the subject of this review. His additional question about contact with an inscribed sphere for general polyhedral types is a different problem.

The crucial definition is in §31(1). For a polyhedron the number, types and arrangement of the faces are prescribed, with the parenthetical **“also auch die Zahl der Ecken”** (thus also the number of vertices). §31(2) separately defines similarity. The defining feature we need is simply the vertex count. The exact modern interpretation of every detail of the arrangement makes no difference to this implication.

| Primary evidence | Where to check |
| --- | --- |
| Jacob Steiner, *Ueber Maximum und Minimum*, second memoir, collected German text, vol. II | [§31, printed p. 272](https://www.e-rara.ch/download/pdf/21729043.pdf#page=31) and [§64 II, printed p. 295](https://www.e-rara.ch/download/pdf/21729043.pdf#page=54). [ETH Zürich, Rar 22746](https://doi.org/10.3931/e-rara-76811) |
| *Sur le maximum et le minimum*, second memoir, contemporary French text | [§31, printed p. 86](https://www.e-rara.ch/download/pdf/1711864.pdf#page=27) and [§64 II, printed p. 108](https://www.e-rara.ch/download/pdf/1711864.pdf#page=49). [ETH Zürich, Rar 5481](https://doi.org/10.3931/e-rara-4443) |
| L. Fejes Tóth, *Extremum Properties of the Regular Polyhedra*, Canadian Journal of Mathematics 2 (1950) | [pp. 22–23](https://doi.org/10.4153/CJM-1950-003-x). He distinguishes Steiner’s fixed type, the false unrestricted twenty-face claim and the stronger twelve-vertex assertion. |

The French §31 opens with the word *prisme* and then gives the face and solid-angle counts for the polyhedron. The German definition uses *Polyeder* directly. Both versions of §64 II put the question in the convex, fixed-area setting.

**Independent count.** A convex polyhedron with 20 triangular facets has $3\cdot20/2=30$ edges since each edge belongs to two facets. Euler’s formula gives $2+30-20=12$ vertices. Even if one weakens the incidence condition to twenty triangular facets, the Lean theorem still applies. A description with twelve marked points and some collapsed or redundant vertices can only reduce the number of extreme points of their convex hull.

## What is formally proved

Write $S(K)$ for normalized two-dimensional Euclidean Hausdorff measure of the whole topological boundary of a set $K$, and $V(K)$ for its ordinary three-dimensional Lebesgue volume. For **every** real $A>0$, `SteinerScope.original` gives a compact convex $P$ with nonempty interior and exactly twelve extreme points. It is a positive dilation followed by a Euclidean isometry of the hull of the three cyclic placements of

$$
(0,\ \pm1,\ \pm\varphi),\qquad \varphi=(1+\sqrt5)/2
$$

with independent signs. It satisfies

$$
S(P)=A,\qquad V(P)=\sqrt{A^3/c},\qquad c=\frac{1080\sqrt3}{7+3\sqrt5}.
$$

Every compact convex $Q\subset\mathbb R^3$ with at most twelve extreme points and $S(Q)=A$ satisfies

$$
V(Q)\le V(P),\qquad V(Q)=V(P)\iff Q=f(P)\ \text{for some Euclidean isometry }f.
$$

This is a maximum attained at each prescribed area. There is no assumed optimizer, smoothness, generic position, face list, positive lower bound on individual areas or edges, balance condition, tangency condition or numerical success condition. A rival of zero volume is permitted and loses strictly. The isometry acts on the entire ambient space. The model is centrally symmetric, so allowing orientation reversal adds no new shape even if congruence is restricted to proper rigid motions.

**Read the independent question first.** The 30-line `HistoricQuestion.lean` imports only Mathlib and states a slightly shorter version without the value of the sharp constant. Its witness has explicitly positive finite volume. It requires finitely many actual extreme points and uses their ordinary natural-number count. It directly compares the two boundary areas. The separate `HistoricAnswer.lean` proves this proposition from `SteinerScope.original`. Rebuilding the question with the project's modules absent from the import path produced the same compiled file byte for byte.

### Attempts to break the implication

| Possible loophole | Finding |
| --- | --- |
| An admissible body might have no allowed finite description | `SteinerScope.vertices` uses Krein–Milman and closedness of a finite convex hull to recover the body from its extreme points. The converse inclusion for finite hulls is checked too. |
| An infinite vertex set might get counted as zero | The main theorem uses extended cardinality, which assigns infinity to infinite sets. The independent question explicitly requires finiteness before the natural-number bound. |
| A face list might omit, duplicate or subdivide facets | The original list identifies facets by the actual support intersections. `SteinerScope.well_defined` proves existence and uniqueness of the count and sum. The final question contains no face lists. |
| An unusual coordinate chart might change area | `SteinerBoundary.boundary_eq` covers the whole boundary. `panel_measure` uses isometric coordinates and normalized Euclidean Hausdorff measure. `panel_ae` proves pairwise overlaps have zero area. `surface_eq` identifies every valid facet sum with that finite boundary measure. |
| A change of units or an infinite measure might invalidate the comparison | Mathlib normalizes the planar measure to ordinary Lebesgue area. An orthonormal unit parallelepiped has volume one. The main comparison uses the measures themselves. Finiteness is proved before any internal conversion to real numbers that could send infinity to zero. |
| The earlier fixed-volume result might leave the historical direction open | `fixed_area` takes $V_*=\sqrt{A^3/c}>0$. The earlier theorem attains that volume with positive area $T$ satisfying $T^3=cV_*^2=A^3$, hence $T=A$. The sharp inequality bounds all rival volumes. Equal volume and area give congruence, and isometries preserve volume. |
| Hidden assumptions could impose regularity on the competitor | The printed type quantifies over arbitrary sets. Only compactness, convexity, the vertex bound and equal boundary area occur on the competitor side. The coordinate model occurs only in the conclusion about the witness. |
| An earlier numerical corner test might be a trusted premise | The checked dependency graph uses only `propext`, `Classical.choice` and `Quot.sound`. The old box estimates, samples and external Python checks are absent from the theorem's hypotheses and axiom list. |

The Mathlib sources at the pinned revision give the [definition of extreme points](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Analysis/Convex/Extreme.lean), the [normalization of Euclidean Hausdorff measure](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Geometry/Euclidean/Volume/Measure.lean) and [Euclidean volume](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/MeasureTheory/Measure/Haar/InnerProductSpace.lean).

## Extra geometric checks outside Lean

### Is the coordinate model regular in the strongest usual sense?

`Review/check_geometry.py` uses pairs of integers $a,b$ for $a+b\varphi$, with $\varphi^2=\varphi+1$. It determines signs by exact comparison with $\sqrt5$. No floating-point or geometric tolerance enters.

All twelve points are distinct, lie on one sphere, and occur in opposite pairs. The script checks the plane of every one of the 220 triples against every remaining vertex. Exactly twenty triples support the hull. Each supporting plane contains only its defining triple. Every facet contains a noncollinear vertex triple, so this exhausts the facets. The thirty edges all have length two, each belongs to two faces, and each vertex has a pentagonal link.

A flag is an incident vertex, edge and face. In a triangle, ordering the three vertices specifies such a flag. Each ordered face gives three linearly independent position vectors with the same Gram matrix. The unique linear map taking one ordered face basis to another is therefore orthogonal. The set of dot-product triples of all twelve vertices against each ordered basis is identical. This proves the map preserves the whole vertex set. All 120 flags pass, so the symmetry group acts transitively on flags.

The origin is interior by central symmetry and full dimension. Summing the absolute tetrahedron determinants gives $6V=40(1+\varphi)$. Each triangle has area $\sqrt3$, so $S=20\sqrt3$. These values independently recover $S^3/V^2=c$. This geometric identification and the historical interpretation are external to the Lean statement, which spells out the coordinates.

### Why the face-count shortcut fails

Here is a concrete convex polyhedron that wins against the regular icosahedron if the only restriction is twenty facets. For $k=0,\ldots,5$ let $u_k$ be the planar unit vector at angle $k\pi/3$ and $w_k$ the one at angle $k\pi/3+\pi/6$. Take the following half-spaces for $(x,z)\in\mathbb R^2\times\mathbb R$.

$$
|z|\le1,\qquad w_k\cdot x\le1,\qquad
\sqrt3\,u_k\cdot x+|z|\le2.
$$

The two horizontal planes, six vertical planes and twelve sloping planes are distinct and tangent to the unit sphere. Each contact point satisfies the other inequalities strictly, so every plane gives a facet. At height $t=|z|$ the slice is the intersection of two regular hexagons with apothems $1$ and $(2-t)/\sqrt3$, rotated by $30^\circ$ relative to one another. For $0\le t\le1/2$ the second hexagon removes six triangles of height $t/\sqrt3$ and apex angle $120^\circ$. Above that transition the second hexagon lies inside the first. The slice area is thus

$$
B(t)=
\begin{cases}
2\sqrt3(1-t^2) & 0\le t\le1/2,\\
(2\sqrt3/3)(2-t)^2 & 1/2\le t\le1.
\end{cases}
$$

Integrating gives $V=2\int_0^1 B(t)\,dt=26\sqrt3/9$. All supporting planes are at distance one from the origin, so decomposition into pyramids gives $S=3V$. Consequently

$$
S^3/V^2=78\sqrt3\approx135.09996 < c\approx136.45952.
$$

The ratio is invariant under scaling. At equal surface area this example has about **0.502% more volume**. As a second check, put $x=(\sqrt3 X,Y)$ so all the linear inequalities become rational. The script enumerates the 1,140 triples of planes, finds 30 vertices, six quadrilaterals, twelve pentagons and two hexagons, and recomputes the same volume by determinants. Its 30 vertices place it outside the theorem.

### Why convexity deserves to stay explicit

Taking a convex hull can worsen the ratio for a nonconvex realization, even when the graph is icosahedral. Here is an analytic stress test. Write $L=1000$, $a=1/L$, $s=\sin(\pi/5)$ and $b=\cos(\pi/5)$. Put two horizontal regular pentagons at heights $0,-1$ with radii $a,1$, respectively, and rotate the lower ring by $\pi/5$ relative to the upper. Join them by the triangular sides of their convex hull. Attach axial pyramids with tips at heights $L$ and $-2$ to the two rings. The embedded surface has twenty triangles and the icosahedral graph.

Its area is

$$
5s\left[a\sqrt{L^2+a^2b^2}+\sqrt{1+b^2}
+\sqrt{1+(b-a)^2}+a\sqrt{1+(1-ab)^2}\right]<13.
$$

The lower pyramid alone has volume $5sb/3>2/3$, giving $S^3/V^2<4944$. The convex hull drops the small ring since its radius is less than the apothem $bL/(L+1)$ of the upper pyramid's cross-section at zero. The resulting bipyramid has area greater than $5s(L+2)$ and volume $5sb(L+2)/3$, hence ratio greater than $45s(L+2)/b^2>22545$. This refutes a possible shortcut to extending the theorem. It says nothing against Steiner’s explicitly convex question and does not settle the nonconvex problem.

## Verification record

The source archive retains all 208 original project modules byte for byte. Its original build and replay records concern the earlier theorem. The review adds three Lean files checked against the prior clean build with Lean 4.35.0, pinned Mathlib and additional Mathlib imports compiled locally. The new files are outside the default Lake target.

| Check | Outcome |
| --- | --- |
| Lean compilation and kernel replay of the supplemental modules | Passed |
| Mathlib-only question compiled without the project on the import path | Passed, identical compiled bytes |
| Lean `leanchecker --from-export` on the fixed-area export | Accepted |
| Nanoda 0.4.19 on the same bytes, rejecting unlisted axioms | 55,087 declarations checked, no errors |
| Independent exact arithmetic on the regular model and twenty-facet example | Passed |

The export contains `SteinerScope.original`, `SteinerBoundary.sharp`, `SteinerBoundary.minimum`, `SteinerScope.well_defined` and their dependencies. The separate short restatement `answerToIcosahedralQuestion` was checked by Lean outside that export. The four-root export is 410,707,429 bytes. Its SHA-256 digest is `6a4df5e8e8e4a1016a83006839a212c474ff9c7678f8b3ad1da5934342333e51`.

From the extracted source root, use `python3 Review/check_geometry.py` for the quick geometric tests. Use `bash Review/replay.sh` with Elan for a new source build and both export checks. The recipe needs the pinned dependencies or network access to obtain them. The recorded runs used local cached dependencies. `Review/Checks.txt` lists the actual commands. To check the proof terms directly without downloading Mathlib, use the separate export archive with the Lean 4.35.0 toolchain on the path.

**What remains a judgment call?** The historical words must be matched to Euclidean geometry, and the standard coordinate model must be identified with Steiner’s regular icosahedron. Both steps are explained above. A human reader can inspect the isolated question and the two printed pages before reading any of the underlying proof. Neither kernel independently interprets historical German or French.

