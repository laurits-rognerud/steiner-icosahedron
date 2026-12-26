# Steiner’s icosahedral conjecture in Lean

At each prescribed positive boundary area, a regular icosahedron uniquely maximizes volume up to isometry among compact convex sets in three dimensions with at most twelve extreme points. The proof and formalization are AI-generated, human-directed and unrefereed.

The [three comparison statements](Challenge.lean) use only Mathlib, with ordinary volume and normalized Euclidean Hausdorff boundary area. [Solution](Solution.lean) derives them from the [boundary and scope theorems](SteinerScopeAudit.lean). The fixed-area maximum, the sharp inequality and the minimum-area conclusion are separate declarations. The historical formulation of the fixed-area problem is discussed in the [scope note](../docs/history.md).

For reproduction, see the [current checks](../verification/README.md). Logs under this directory with the extension `.txt` belong to [v1.0.0](https://github.com/laurits-rognerud/steiner-icosahedron/tree/v1.0.0). They were preserved for comparison.

## Underlying twelve-vertex theorem

[SteinerRigid.steiner](SteinerRigid/Target.lean) proves [Steiner.Target](Steiner/Target.lean). [SteinerRigid.fixed_volume](SteinerRigid/Minimum.lean) constructs a minimizer at every positive volume. The following outline includes the stronger facet-count estimates proved in the development. Only the three explicit claims in [Challenge](Challenge.lean) are selected by Comparator.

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
