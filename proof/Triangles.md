# Steiner in Lean | The equilateral triangle

**The planar maximization theorem is proved.** For a filled triangle $T$ of area $3\sqrt3\,b^2$ with $b\ge 0$, let $E_b$ have vertices $(-2b,0)$ and $(b,\pm\sqrt3 b)$. Let $D_s$ be the closed disk of radius $s$ centered at the origin. Then

$$
|T\cap D_s|\le |E_b\cap D_s| \qquad (s\ge 0).
$$

Here $|\cdot|$ denotes planar area. The position of $T$ is arbitrary. The comparison holds simultaneously for all radii, including when $T$ is degenerate. For $b>0$, equality at the **single radius** $s=b$ holds exactly when $T$ is a centered equilateral triangle. At larger radii that contain both triangles, equality alone would tell us nothing about their shapes.

[triangle_max](SteinerTriangle/Plane.lean) and [incircle_iff](SteinerTriangle/Sharp.lean) give the precise statements. [triangle_comparison](SteinerTriangle/Comparison.lean) supplies the hypothesis in the earlier radial reduction for every admissible original system. [equation_eight](SteinerTriangle/Reduction.lean) now takes only a candidate and positive requested heights.

The [hull reduction](Hull.md) supplies the count. The [scalar proof](Scalar.md) establishes the remaining score conditions, and the [rigidity proof](README.md) recovers the global model. None of these proofs relies on numerical sampling.

## Simultaneous comparison by a minimum

For a positive-area triangle, rotate the coordinates about the origin and order the base endpoints so the vertices are $(a,e),(c,l),(c,u)$ with $a<c$ and $l<u$. The vertical section at coordinate $x$ has length $(u-l)(x-a)/(c-a)$ for $a\le x\le c$. Centering each of those intervals on the horizontal axis preserves the area and gives the triangle with vertices $(a,0),(c,-w),(c,w)$, where $w=(u-l)/2$. Every vertical section of every centered disk is empty or already centered. The new overlap is the smaller of the two lengths whenever both intervals are nonempty. Integration proves the simultaneous improvement. See [Rows](SteinerTriangle/Rows.lean), [Sym](SteinerTriangle/Sym.lean) and [Area](SteinerTriangle/Area.lean).

Consider all such isosceles triples $(a,c,w)$ of the prescribed area whose triangles do at least as well as the original $T$ on every disk. This set is nonempty by the first centering. Minimize the sum of squared vertex distances from the origin,

$$
J=a^2+2(c^2+w^2).
$$

The area condition is $(c-a)w=|T|$. Bounding $J$ by its value on the first centered triangle bounds all three coordinates. For each fixed disk the comparison condition is closed. Indeed, if it fails, the intersection lies in an open set of smaller area than the required threshold. Compactness of the simplex of barycentric weights keeps nearby clipped triangles inside that open set. Intersecting all these closed conditions and minimizing on the compact sublevel set proves attainment. See [Compact](SteinerTriangle/Compact.lean) and [Minimum](SteinerTriangle/Minimum.lean).

Now take the sloping side from $(a,0)$ to $(c,w)$ as the new base and center again in a rotated frame. In coordinates $(a',e'),(c',l'),(c',u')$ for that frame the decrease in the sum of squared distances is exactly

$$
(e')^2+2\left(\frac{l'+u'}2\right)^2.
$$

The result remains admissible, so both terms vanish at the minimum. The two new base endpoints have equal norms, and the remaining vertex is orthogonal to their difference. In the first frame this says

$$
a^2=c^2+w^2,\qquad ac=c^2-w^2.
$$

Thus $(c-a)(a+2c)=0$, so $a=-2c$ and $w^2=3c^2$. The prescribed area fixes $c=b$. This gives the centered equilateral model in one more choice of base. See [Leg](SteinerTriangle/Leg.lean) and [Identify](SteinerTriangle/Identify.lean).

## Equality and the radial cutoff

Equality at the inradius forces $D_b\subseteq T$ by closedness and equality of the cut areas. Use the original unsymmetrized coordinates. The rightmost point gives $c\ge b$. The chord at $x=-b/2$ has length $\sqrt3 b$, so

$$
\sqrt3 b\le\frac{-b/2-a}{c-a}(u-l), \qquad
(c-a)(u-l)=6\sqrt3 b^2.
$$

Consequently $(c-a-3b)^2+6b(c-b)\le0$. This forces $c=b$, $a=-2b$, $u-l=2\sqrt3 b$ and, from the two chord endpoints, $u+e=\sqrt3 b$. The upper side bounds the linear functional $3by-(u-e)x$ by $b(2u+e)$. Testing the disk in the direction of its outward normal gives $\sqrt{(u-e)^2+9b^2}\le 2u+e$. Squaring leaves $3e^2\le0$, and hence $e=0$. [Chord](SteinerTriangle/Chord.lean), [Tangent](SteinerTriangle/Tangent.lean) and [Centered](SteinerTriangle/Centered.lean) turn this into equality of sets up to a linear Euclidean isometry.

For height $t>0$ and sphere radius $H\ge0$, the [radial integral](Radial.md) uses weight
$t\max(H^3/(t^2+\|y\|^2)^{3/2}-1,0)/3$ at the planar point $y$. Its cutoff is $Y=\sqrt{\max(H^2-t^2,0)}$. [triangle_flux](SteinerTriangle/Comparison.lean) proves maximality for every such weight. For positive inradius $b$ the [sharp statements](SteinerTriangle/Sharp.lean) distinguish the following regimes.

| Range | Equality in the integral |
| --- | --- |
| $Y\ge b$ | Exactly the centered equilateral triangles. This includes $Y=b$ by continuity of the cut areas. |
| $0<Y<b$ | Exactly the triangles containing $D_Y$. |
| $H\le t$ | The weight vanishes. |

In the regular parameter case $Y=2b$, the cutoff reaches the circumradius. Even if the true section has extra cuts, equality of integrals gives equal cut areas at $2b$ by continuity. This is the entire model area. A compact subset of the convex outer triangle with that area cannot omit an interior point, and closedness recovers the boundary. See [NoLoss](SteinerTriangle/NoLoss.lean) and [TightSection](SteinerTriangle/TightSection.lean).

## What the triangle step gives

[Vertices](SteinerTriangle/Vertices.lean) and [Facet](SteinerTriangle/Facet.lean) convert the half-space representation to a filled triangle. The three side slacks are linear on homogeneous coordinates. Their map is bijective, and boundedness forces the inverse images of the three coordinate vectors to have positive first coordinate. Normalization gives three vertices and barycentric weights for every point of the facet. [Comparison](SteinerTriangle/Comparison.lean) also covers translations and dilations of scale zero. The square-pyramid example [pyramid_triangle](SteinerTriangle/Reduction.lean) applies this to the facet that disappears when the heights change.

[normalized_bound](SteinerTriangle/Normalized.lean) works with an original half-space system of surface area one, positive heights, exposed facets and $N\le20$ facets. Write $V$ for its volume, $c=1080\sqrt3/(7+3\sqrt5)$ and $\epsilon_N=(3/800)\min(20-N,2)$. The remaining premise is that whenever $1/V^2\le c(1+\epsilon_N)$, the predicate **LocalBounds** holds for the given system. Under this premise Lean proves the following alternative.

* $c(1+\epsilon_N)V^2<1$.
* $N=20$, $cV^2=1$ and every original facet is an equilateral triangle of area $1/20$.

More precisely, [equality_faces](SteinerTriangle/Conclusion.lean) proves that every selected discount is zero, every requested and attained height is one, and all actual comparison sections coincide with their enclosing triangles. Set $r=(3-\sqrt5)/2$ and $V_0=20\sqrt3\,r^2$. The comparison volume is $V_0$. In its own plane chart each original face scales by the same $\sqrt{3V_0}$ and translates to a centered equilateral triangle of inradius $r$. The statement allows a separate translation on each facet. [Translation agreement](SteinerRigid/Translate.lean) controls them along the required edges. [Ratio](SteinerTriangle/Ratio.lean) recovers the original volume ratio using the volume inequality and the pyramid formula.

This chapter describes the input to the current [hull reduction](Hull.md), which proves the count component of LocalBounds and transfers the result back to arbitrary hulls.
