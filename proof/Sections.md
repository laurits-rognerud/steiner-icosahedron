# Steiner in Lean | Facet support comparison

**Start with [equation_three](SteinerSection/Comparison.lean) and [triangle_support](SteinerSection/Triangle.lean).** This is a cumulative Lean 4 project for equations (2) and (3) on pages 2 and 3 of *Steiner / Twelve Vertices*, research draft of 24 December 2026. The package includes the polygon proof, the three-dimensional volume proof, the new facet comparison, exact examples and checks. The [full theorem](SteinerRigid/Target.lean) uses these comparisons.

## Statements

Let $P$ be a compact intersection of finitely many closed half-spaces $n_i\cdot x\le b_i$ in Euclidean three-space. Each $n_i$ has norm one. There is a common strictly feasible point. Each original plane has a witness on it that satisfies all other inequalities strictly. This is [Original](SteinerSection/Base.lean). The numbered theorems assume positive $b_i$, so the origin supplies the interior point. Arbitrarily many facets may meet at a vertex.

Let $Q$ be given by the same normals at positive distances $d_i$. Write $s_i=\max_{x\in Q}n_i\cdot x$. The proof obtains compactness, attainment and $0<s_i\le d_i$, even if the plane at $d_i$ is redundant. In the orthonormal frame of plane $i$, let $P_i$ be the old facet, $a_i$ its area and $F_i$ the section of $Q$ at the attained support $s_i$. An adjacent label $j$ means two distinct common points of the original facets. Let $L_{ij}$ be their common edge length, $c_{ij}=n_i\cdot n_j$, and $u_{ij}$ the unit conormal of that side within facet $i$. The signed quantities are

$$
\gamma_{ij}=\frac{s_j-c_{ij}s_i}{\sqrt{1-c_{ij}^2}},\qquad
m_i=\frac12\sum_{j\sim i}L_{ij}\gamma_{ij},\qquad
T_i=\{y : u_{ij}\cdot y\le\gamma_{ij}\text{ for all } j\sim i\}.
$$

Lean uses the norm of the tangential component in the denominator. [sine_sq](SteinerVolume/Frame.lean) gives the squared identity. The implementation of $m_i$ sums over all nonparallel cuts. [vertex_length_zero](SteinerVolume/Edges.lean) removes the empty and one-point intersections. [SideCount](SteinerSection/SideCount.lean) shows a genuine side cannot come from parallel planes.

The new results include the stronger chain

$$
0\le m_i,\qquad 0\le |F_i|\le |T_i|\le \frac{m_i^2}{a_i}.
$$

Here vertical bars denote planar area. For a triangular original facet, $T_i=z+(m_i/a_i)P_i$ for some planar vector $z$. Thus $|T_i|=m_i^2/a_i$ and at zero scale $T_i$ is a singleton. The actual section $F_i$ can be strictly smaller. The more general [support_section](SteinerSection/Comparison.lean) only needs $Q$ compact and nonempty.

The previous [volume comparison](SteinerVolume/Comparison.lean) is included. With $V$ the volume of $P$ and $w=\sum_i a_i s_i$, equation (2) reads

$$
\operatorname{vol}(Q)\le\frac{w^3}{27V^2},
\qquad \sum_i s_i m_i\le\frac{w^2}{3V}.
$$

## Proof guide

| Source | Argument |
|---|---|
| [Plane](SteinerPilot/Plane.lean), [First](SteinerVolume/First.lean), [Second](SteinerVolume/Second.lean) | The old proofs differentiate polygon area and polyhedron volume under signed plane motions. The facet area derivative is $2m_i$. |
| [Base](SteinerSection/Base.lean), [Planar](SteinerSection/Planar.lean) | The true support is attained, $F_i$ is compact and nonempty, $F_i\subseteq T_i$, and $a_i>0$. Differentiate the squared planar Brunn–Minkowski lower bound from the right. The argument allows zero-area summands. |
| [Comparison](SteinerSection/Comparison.lean) | For any compact nonempty $K\subseteq T_i$, extend the three-dimensional velocities on planes that miss the facet or touch a vertex. Compactness of $K$ supplies large enough offsets, and the changed terms have zero edge length. The moving facet contains $P_i+tK$ for small positive $t$. This yields $\sqrt{a_i |K|}\le m_i$. |
| [Identities](SteinerSection/Identities.lean) | A dilation gives the signed area identity. Singleton comparisons in opposite directions give the length-weighted balance of conormals. |
| [Recovery](SteinerSection/Recovery.lean), [Envelope](SteinerSection/Envelope.lean) | At the original offsets the old side constraints recover $P_i$. An extra point would give a disk outside $P_i$ by moving towards a strict interior point, contradicting the compact-set comparison. A small translated copy of any envelope then fits in $P_i$, proving compactness. Take $K=T_i$. |
| [ThreeSides](SteinerSection/ThreeSides.lean), [Triangle](SteinerSection/Triangle.lean) | The linear map from one scale and two translation coordinates to the side offsets is injective. With three sides it is onto. The mixed-area identity fixes the scale. Compactness rules out nonzero recession directions, including at scale zero. |

## Exact checks

The [original test pyramid](SteinerVolume/PyramidTest.lean) has sloping faces $\pm3x+4z\le4$ and $\pm3y+4z\le4$, base $z\ge-1$, and a sixth plane $3x+4y\le10$. [PyramidSides](SteinerSection/PyramidSides.lean) verifies that the sixth facet is a triangle by identifying its three neighbors. The [earlier regression](SteinerVolume/Regression.lean) also checks an edge disappearing at a four-facet apex.

| Test | Checked outcome |
|---|---|
| [Sharp](SteinerSection/Sharp.lean) | For every original body, $Q=P$ gives $m_i=a_i>0$ and equality in (3). |
| [Collapse](SteinerSection/Collapse.lean) | Move the sixth unit-normal plane from 2 to 4. Its true support is $56/15$. The section and its envelope consist of the point $(8/3,8/3,-1)$ in spatial coordinates, and $m_i=0$. |
| [Strict](SteinerSection/Strict.lean) | Move the sixth plane to $1/5$. The point $(-11/5,19/10,-1/2)$ lies on the new plane and strictly inside the three original side constraints. It violates a further constraint. Lean turns the resulting open gap into $0<|F_i|<|T_i|=m_i^2/a_i$. |

These are formal examples, with exact rational coordinates and measure comparisons. There is no numerical sampling in the proofs.
