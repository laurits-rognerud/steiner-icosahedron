# Steiner in Lean | Facet-area spread

[SteinerSpread.spread](SteinerSpread/Spread.lean) proves the spread bound on page 4 of *Steiner / Twelve Vertices*, research draft of 24 December 2026, and strengthens it by the number of facets. [SteinerSpread.strengthened_five](SteinerSpread/Faces.lean) gives the improved individual bounds. The statements use the actual areas of Euclidean facets.

## Hypotheses and results

Let $P$ be a compact intersection of $n\le20$ closed half-spaces in Euclidean three-space with unit normals and positive heights. Each plane must contain a point satisfying all the other inequalities strictly. Let $V$ be the volume and $a_i$ the area of facet $i$. Assume the normalization and the candidate inequality (1)

$$
\sum_i a_i=1,\qquad V^{-2}\le c(1+\epsilon),\qquad
c=\frac{1080\sqrt3}{7+3\sqrt5},\qquad
\epsilon=\frac{3}{800}\min(20-n,2).
$$

[Candidate](SteinerSpread/Upper.lean) packages these hypotheses, allowing a general nonnegative $\epsilon$. The function _slack_ specializes the allowance to (1). Add $20-n$ zeros to the area list to obtain $\tilde a$. The spread is

$$
U=\sum_{j=1}^{20}(\tilde a_j-1/20)^2
=\sum_{i=1}^n a_i^2-1/20.
$$

Every bound in the table is strict. The terminating decimals are exact rationals.

| Real facets | Spread | Each real area |
|---|---|---|
| 20 | $U<0.008317$ | $0<a_i<5/36$ |
| 19 | $U<0.00941$ | $0<a_i<0.13277$ |
| 18 | $U<0.0105$ | $0<a_i<0.1239$ |
| 17 | $U<0.0105$ | $0.0191<a_i<0.09855$ |
| At most 16 | Impossible under (1) | |

In particular $U<21/2000$ and $0<\sqrt{20a_i}<5/3$. The positive numerical lower bound in the last feasible row applies only to 17 facets. The proof does not exclude arbitrarily small positive areas for 18 to 20 facets.

## Proof guide

[Upper](SteinerSpread/Upper.lean) gives both bounds of (4) using the earlier [volume and mixed-area results](Sections.md). For positive distances $d_i$ let $Q$ have the same normals with these new heights, and write $w=\sum_i a_i d_i$. The volume satisfies $|Q|\le V_0(1+\epsilon)w^3$ with $V_0=c/27$. The mixed-area comparison uses attained supports even when a new plane is redundant.

[Padding](SteinerSpread/Padding.lean) and [Moments](SteinerSpread/Moments.lean) suppose $U\ge u>0$. Choose a positive step $\xi$ with $\xi^2<u$, $\xi/u\le20/9$ and $\xi<1$. Set $e_j=-\xi(\tilde a_j-1/20)/U$ and $d_j=1+e_j$. All distances are positive and at most $H=10/9$. Only the real planes define $Q$. The padded sums satisfy $\sum e_j=0$ and $\sum e_j^2=\xi^2/U$, while $w=1-\xi$.

[Cap](SteinerSpread/Cap.lean) integrates the disk sections of a closed spherical cap in an orthonormal frame. A cap at distance $0\le t\le H$ has volume $C_H(t)=\pi(H-t)^2(2H+t)/3$. [Union](SteinerSpread/Union.lean) bounds the missing part of the ball by the sum of the cap volumes, with overlaps allowed. [Loss](SteinerSpread/Loss.lean) adds the nonnegative fictitious cap terms. In the expansion of $C_H(1+e_j)$, the linear terms cancel and the cubic term is bounded using $e_j\le \xi/(20u)$. Consequently

$$
|Q|\ge L(u,\xi)=\frac{4\pi H^3}{3}-20C_H(1)
-\pi\left(1+\frac{\xi}{60u}\right)\frac{\xi^2}{u}.
$$

[Spread](SteinerSpread/Spread.lean) rules out $U\ge u$ whenever the lower bound exceeds the upper bound. [Margins](SteinerSpread/Margins.lean) and [Cauchy](SteinerSpread/Cauchy.lean) prove the following exact lower bounds for $L(u,\xi)-V_0(1+\epsilon)(1-\xi)^3$. The calculations use rational inequalities for $\pi$ and $V_0$ in Lean.

| Allowance | $u$ | $\xi$ | Gap greater than |
|---|---|---|---|
| Draft, $\epsilon=6/800$ | $11/1000$ | $1/50$ | $1/400$ |
| $\epsilon=3k/800$, $k=0,1,2$ | $(832+109k)/100000$ | $11u/5$ | $1/50000$ |
| $\epsilon=0$ | $8317/1000000$ | $11u/5$ | $1/250000$ |

The last line improves the first entry of the three-value family. Cauchy–Schwarz on real facets gives $1\le n(U+1/20)$. Removing the selected facet first gives $(1-a_i)^2\le(n-1)(U+1/20-a_i^2)$. [Faces](SteinerSpread/Faces.lean) converts these bounds to the table and proves equation (5).

## What the reduction now uses

[Charges](SteinerSpread/Charges.lean) proves the weighted-distance identity, the price identity and the upper bound for the sum of the clipped charges with any positive model factors. [Bridge](SteinerSpread/Bridge.lean) supplies these and the spread and volume bounds to [Steiner.close](Steiner/Close.lean). For the later distances $d_i=1-(14/5)(a_i-1/20)-f_i$, $0\le f_i\le3/50$, Lean proves $311/450<d_i<114/100$. It also checks the clipped radii belong to $[0,63/50)$.

The theorem _close_with_spread_ takes additional inputs. The [radial integral](Radial.md), [triangle comparison](Triangles.md) and [hull reduction](Hull.md) supply the geometry and the count. [SteinerScalar](Scalar.md) proves the simultaneous scalar conditions.
