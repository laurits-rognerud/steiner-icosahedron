# Steiner in Lean | Radial deficit

[Equation (6)](SteinerRadial/Deficit.lean) is proved in Lean. The main strengthening is [exact_deficit](SteinerRadial/Exact.lean). The disk comparison is also proved. The planar triangle input to this layer is proved in [SteinerTriangle](SteinerTriangle/Comparison.lean). See the [triangle proof](Triangles.md) for the unconditional comparison and [the scalar proof](Scalar.md) for the score bounds.

This cumulative project follows pages 5, 6 and 8 of *Steiner / Twelve Vertices*, research draft of 24 December 2026. Earlier results are described in [Sections.md](Sections.md) and [Spread.md](Spread.md).

## Main result

Take finitely many unit vectors $n_i$ in Euclidean three-space and positive heights $t_i$. Suppose the intersection $Q$ of the closed half-spaces $n_i\cdot x\le t_i$ is compact. For each $i$, use the orthonormal frame of [SteinerVolume.Frame](SteinerVolume/Frame.lean) to identify the plane at height $t_i$ with $\mathbb R^2$. Let $D_i$ be the actual section of $Q$ at that height. This can be empty. For the closed ball $B_H$ of radius $H\ge0$ centered at the origin, write

$$
L_t(y)=\sqrt{t^2+\|y\|^2},\qquad
J_{H,t}(y)=\frac t3\max\left(\frac{H^3}{L_t(y)^3}-1,0\right),\qquad
I_i(H)=\int_{D_i} J_{H,t_i}(y)\,dy.
$$

[clipped_bound](SteinerRadial/Deficit.lean) proves

$$
\frac{4\pi H^3}{3}\le |Q\cap B_H|+\sum_i I_i(H)\le |Q|+\sum_i I_i(H).
$$

Here $|\cdot|$ denotes volume. The first inequality allows repeated constraints. The second is volume monotonicity, used in _radial_bound_. Specializing to the draft radius $R$ gives _equation_six_. No bound on the facet count, normalization of the original area, or near-optimality assumption is required.

When the normals are distinct, the first inequality is an equality. Equivalently,

$$
\boxed{\quad |Q|+\sum_i I_i(H)-\frac{4\pi H^3}{3}=|Q\setminus B_H|.\quad}
$$

[Equality](SteinerRadial/Equality.lean) shows that the right side vanishes precisely when $Q\subseteq B_H$. If a point protrudes, moving it slightly toward zero keeps it outside and makes every constraint strict. It therefore gives an open set of positive volume outside the ball. Distinctness follows from the original strict facet witnesses.

## Proof of the integral and the cover

At height $s\ge t$, the continuation of a ray through $(t,y)$ has coordinates $(s,(s/t)y)$. It is inside the ball exactly when $sL_t(y)\le Ht$. In particular, if $L_t(y)>H$, the allowed interval is empty. The area dilation factor in the slice is $(s/t)^2$. Integrating gives

$$
\int_{[t,Ht/L_t(y)]}(s/t)^2\,ds=J_{H,t}(y).
$$

| Source | Checked step |
|---|---|
| [Weight](SteinerRadial/Weight.lean), [Vertical](SteinerRadial/Vertical.lean) | Continuity, nonnegativity and the integral along one ray, including empty intervals. |
| [RaySet](SteinerRadial/RaySet.lean), [Slices](SteinerRadial/Slices.lean), [Fubini](SteinerRadial/Fubini.lean) | Compact parametrized set, area dilation and Fubini in both orders. The integral equals the volume swept out by any compact section. |
| [Geometry](SteinerRadial/Geometry.lean), [Cover](SteinerRadial/Cover.lean) | For a point $x$ outside $Q$, let $\lambda$ be the maximum of $(n_i\cdot x)/t_i$. Then $\lambda>1$ and $x/\lambda$ belongs to a requested section at every maximizing index. The cover needs only one such index. |
| [Null](SteinerRadial/Null.lean), [Exact](SteinerRadial/Exact.lean) | A tie between distinct normals lies in the proper plane $(t_i n_j-t_j n_i)\cdot x=0$. The overlap of one region with $Q$ lies on its supporting plane. Both overlaps have zero volume. |
| [Actual](SteinerRadial/Actual.lean), [AtEquality](SteinerRadial/AtEquality.lean) | A plane requested beyond its support contributes zero at every ball radius. The exact pyramid regression has requested height $4$ and attained support $56/15$. |

## Disk model and equality of intersection areas

[Disk](SteinerRadial/Disk.lean) proves that $J_{H,t}$ is positive exactly for $\|y\|<Y$, where $Y=\sqrt{H^2-t^2}$ with the real square root interpreted as zero for nonpositive input. [Rearrangement](SteinerRadial/Rearrangement.lean) gives the following quantitative comparison. Write $D_b$ for the centered disk of radius $b\ge0$, $G_\circ(H,t,b)$ for its integral and $k$ for the weight at distance $b$. For every measurable planar set $A$ of finite area,

$$
\int_A J_{H,t}\le G_\circ(H,t,b)+k\left(|A|-\pi b^2\right).
$$

Here $|A|$ is planar area. The proof compares the indicators pointwise after subtracting the boundary weight. In particular the disk maximizes the integral at fixed area.

[FullCap](SteinerRadial/FullCap.lean), [Rescale](SteinerRadial/Rescale.lean) and [Formula](SteinerRadial/Formula.lean) verify the page 8 disk formula for $0<t\le H$. For $0\le b\le Y$, put $h=\sqrt{t^2+b^2}$. The smaller sphere of radius $h$ has a cross-section of radius $b$. On that disk, $J_{H,t}=(H/h)^3 J_{h,t}+((H/h)^3-1)t/3$. Integrating the smaller weight gives its whole cap, so

$$
G_\circ(H,t,b)=\frac{2\pi H^3}{3}\left(1-\frac{t}{h}\right)-\frac{\pi t b^2}{3}.
$$

For $b\ge Y$, the value is $\pi(H-t)^2(2H+t)/3$. Both formulas hold at the join.

[Threshold](SteinerRadial/Threshold.lean) and [Layers](SteinerRadial/Layers.lean) turn a comparison of ordinary intersection areas into an integral comparison. If compact planar sets $A,C$ satisfy $|A\cap D_u|\le |C\cap D_u|$ for every $u\ge0$, then the integral on $A$ is at most the integral on $C$. [Continuity](SteinerRadial/Continuity.lean) bounds the change in intersection area by the area of the intervening annulus. Consequently [Rigidity](SteinerRadial/Rigidity.lean) proves that equal integrals force equal intersection areas at every $0<u<Y$. If $D_u\subseteq C$ at such a radius, then $D_u\subseteq A$.

## Triangular model

[Model](SteinerRadial/Model.lean) uses the triangle with vertices $(-2b,0)$ and $(b,\pm\sqrt3 b)$. It contains $D_b$, is contained in $D_{2b}$, and has [area](SteinerRadial/ModelArea.lean) $3\sqrt3\,b^2$. Its integral is monotone in the inradius and saturates at $Y$. No closed form for its unsaturated integral is claimed.
