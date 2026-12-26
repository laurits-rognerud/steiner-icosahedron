# Steiner in Lean | The sharp volume inequality

**The inequality is unconditional in Lean.** For every finite set $X$ of at most twelve points in Euclidean three-space with full-dimensional convex hull $P$, let $S$ be its surface area, $V$ its volume and $n$ its number of facets. Theorem [twelve_vertices](SteinerScalar/Sharp.lean) proves the existence of a surface listing and, for every valid listing,

$$
c V^2 \le S^3, \qquad c=\frac{1080\sqrt{3}}{7+3\sqrt{5}}.
$$

It also proves $0<V$, $0<S$, $n\le20$, and

$$
n<20\quad\Longrightarrow\quad
c\left(1+\frac{3}{800}\min(20-n,2)\right)V^2 < S^3.
$$

[eleven_strict](SteinerScalar/Sharp.lean) proves the strict factor $1+3/400$ for at most eleven generators. The constants, explicit regular model, definition of surface area and allowed redundant generators are those of the earlier [specification](Steiner/Target.lean). The theorem has no numerical certificate, combinatorial, fixed-point or rigidity hypothesis.

## Equality

The regular model attains equality. Equality forces twelve indispensable points and twenty congruent equilateral triangular facets of area $S/20$. The [final proof](SteinerRigid/Target.lean) uses the additional unit-support and alignment data in [equality_faces](SteinerTriangle/Conclusion.lean) to establish a common similarity. This avoids a general classification of equilateral polyhedra.

## From simultaneous prices to a scalar problem

1. [Boundary](SteinerScalar/Boundary.lean), [Telescope](SteinerScalar/Telescope.lean), [Cell](SteinerScalar/Cell.lean) and [Degree](SteinerScalar/Degree.lean) give an integer-valued proof on a subdivided cube. Recursively take signed boundary sums of a coordinate label times the weight for the remaining labels. Two successive boundary sums cancel. A cell with a constant label has zero weight, while the whole cube has weight one by telescoping over opposite faces. Thus some cell changes every coordinate label.
2. [Mesh](SteinerScalar/Mesh.lean) and [FixedPoint](SteinerScalar/FixedPoint.lean) pass from cells to approximate zeros by uniform continuity and to an exact zero by minimizing the residual on the compact cube. This proves the weak boundary sign theorem and the cube fixed-point theorem in all finite dimensions.
3. [Support](SteinerScalar/Support.lean) shows that the true supports have Lipschitz constant $513/311$ for the supremum norm on the band $311/450<t_i<114/100$. Dilation handles loss of contact with a requested plane. [Choice](SteinerScalar/Choice.lean) applies the fixed-point theorem on the discount cube $[0,3/50]^n$. A single vector of distances satisfies equation (9), using the actual clipped radii of equation (7).
4. For normalized area $a$ put $x=\sqrt{20a}$. The earlier spread proof gives $0<x<5/3$. [scalar_inequality](SteinerScalar/Central.lean) holds for $0\le x<5/3$ and **every** nonnegative model radius $b$. This covers the complete required domain, without claiming the unused strip up to $7/4$ from the draft. The disk score is strictly below $3/100$. The triangle score is at most zero, with a zero possible only at $(1,r)$, where $r=(3-\sqrt5)/2$.
5. [Reduction](SteinerScalar/Reduction.lean) translates these results to the existing system-dependent scores. [scalar_input](SteinerScalar/Central.lean) discharges the old ScalarInput proposition, and [Sharp](SteinerScalar/Sharp.lean) specializes the previous hull results.

## Strict regions

The actual disk formula and an equal-area disk bound for triangles suffice away from equality. For the comparison disk only, reduce its radius to the positive part of the radial weight. The charge keeps the original radius. [Clip](SteinerScalar/Clip.lean) verifies that clipping preserves the discount. [Algebra](SteinerScalar/Algebra.lean) and [Comparison](SteinerScalar/Comparison.lean) use outward rational bounds and clear a square root to obtain a sufficient polynomial sign. Both signs of the quantity being compared to the square root are covered.

The six coefficient files DiskLow, DiskMid, DiskHigh, TriLow, TriMid and TriHigh each prove their exact polynomial identity by ring normalization. [Warp](SteinerScalar/Warp.lean) and [Check](SteinerScalar/Check.lean) verify positivity on 25 rectangles in total. A variable in $[u/d,v/d)$ is represented as $(u+vz)/(d+dz)$ with $z\ge0$. Clearing denominators twice leaves integer coefficients. Nonnegativity of these coefficients and strict positivity of the constant term suffice. Every coefficient test uses kernel reduction. The endpoint conventions are checked in [Disk](SteinerScalar/Disk.lean) and [Window](SteinerScalar/Window.lean).

The remaining region has $4/5\le x<67/50$ and $27/100\le b<h(x)$, with $h(x)=0.53$ for $x<0.94$, $0.57$ for $0.94\le x<1.04$, and $0.60$ thereafter. The discount vanishes throughout. In particular $t=57/50-7x^2/50$.

## A cubic bound at the clipping transition

Write $R=\sqrt{1+4r^2}$, $Y=\sqrt{R^2-t^2}$, and $[u]_+=\max(u,0)$. Define

$$
H(w)=2R^3\left(\frac{\pi}{3}-\arctan\frac{\sqrt{3}}{\sqrt{1+4w^2}}\right).
$$

For $0<t<R$ and $0\le b\le Y$, [triangle_major](SteinerScalar/Excess.lean) and angle_ratio give

$$
G_\triangle(t,b)\le H(b/t)-\sqrt{3}\,t b^2+
\frac{t\,[4b^2-Y^2]_+^3}{8 R^2\sqrt{3}\,Y^2}.
$$

The bound integrates the signed kernel and pays only for its negative part. [Wedge](SteinerScalar/Wedge.lean) and [WedgeSlice](SteinerScalar/WedgeSlice.lean) reduce to three rotated sectors and one-dimensional slices. [Cut](SteinerScalar/Cut.lean), [Line](SteinerScalar/Line.lean), [Row](SteinerScalar/Row.lean) and [Angular](SteinerScalar/Angular.lean) bound the negative part on each slice and integrate its upper bound. This gives a cubic correction which vanishes even at the clipping transition.

On $1/4\le w\le17/25$, [Anchor](SteinerScalar/Anchor.lean), [Slope](SteinerScalar/Slope.lean) and [Cubic](SteinerScalar/Cubic.lean) prove

$$
H(w)\le \frac{4\pi R^3}{60}
 +\sqrt{3}(2r+2r^2)(w-r)+1.05(w-r)^2-2(w-r)^3.
$$

The exact identity $\arctan(\sqrt{3}/R)=3\pi/10$ anchors the value. The derivative comparison factors out $w-r$ before bounding its sign. [Cancel](SteinerScalar/Cancel.lean) then cancels the constant and linear terms of the full score. The upper bound becomes $\sqrt{3}(A a^2+B a v+C v^2)$ for $a=x-1$ and $v=b-r$, with variable coefficients from [Certified](SteinerScalar/Certified.lean).

[Enclosure](SteinerScalar/Enclosure.lean) and [Rounded](SteinerScalar/Rounded.lean) prove directed rounding for integer endpoints in units of $10^{-9}$. [Verify](SteinerScalar/Verify.lean) describes both finite checks. [Matrix](SteinerScalar/Matrix.lean) allows a negative definite coefficient matrix, a favorable mixed term with both diagonal coefficients negative, or strict negativity of the evaluated quadratic on the whole box. [Checks](SteinerScalar/Checks.lean) evaluates the two recursive checks by Lean kernel reduction. The recursive cover includes both children at a split and contains the boundary. No file containing sampled scores or external interval library is trusted.

## Verification

Lean and Mathlib are pinned to 4.35.0. In the project root run

~~~sh
lake exe cache get
lake build
python3 scripts/check.py
lake env lean scripts/Interface.lean
lake env lean scripts/Counts.lean
LEAN_NUM_THREADS=1 lake env leanchecker --verbose SteinerScalar
~~~

Counts.lean is diagnostic. It reports 38 subintervals and 161 rectangles, respectively, for the two central checks. The proofs evaluate the checks themselves, independently of the diagnostic. The outer polynomial tests use an additional 25 rectangles.

See the [main verification record](README.md) for the full proof. The scalar layer adds 231 audited declarations.

The modular sources here suffice to reproduce the entire scalar proof. The optional companion SteinerScalarCertificate.lean collects the 44 implementation files in dependency order. It imports SteinerCount. Use the collected file or SteinerScalar in a given session because both declare the same names.

This is AI-assisted formal work. The Lean target is explicit so that independent reviewers can check the formulation and the correspondence with the intended geometric problem.
