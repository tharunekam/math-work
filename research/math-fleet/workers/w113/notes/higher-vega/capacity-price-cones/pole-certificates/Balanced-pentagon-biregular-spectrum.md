# Exact sparse-half spectrum for biregular edge blocks of a balanced pentagon

Let the five classes of a weighted C₅ template have mass 1/5 each. Edges occur only between consecutive classes. For each of the five allowed class pairs, suppose each vertex on either side has degree p/5 into the other side. In graphons this assertion is almost everywhere. We call p the common relative block density. The arrangement of the edges within those blocks is unrestricted.

For every p≥5/8, **every** such graph has minimum unordered physical-half energy exactly p/50. Over all graphons satisfying these hypotheses, the exact smallest possible β at each density p∈[0,1] is

| Relative block density p | Smallest possible β |
| --- | --- |
| 0≤p≤1/2 | 0 |
| 1/2≤p≤5/8 | (2p−1)/20 |
| 5/8≤p≤1 | p/50 |

The lower bounds apply to every finite weighted example. All rational parameters are attained already by finite simple graphs with equal vertex weights. The value 5/8 is the exact threshold for the universal identity β=p/50.

## One rectangle per allowed pair

Use relative measure one on each class. For a half let s_i∈[0,1] be the selected proportion of class i, so Σs_i=5/2. Let x,y be two consecutive proportions. Write d=1−p. The selected relative edge weight in their block is at least

    L_p(x,y) = max{0, x(y−d), y(x−d), p(x+y−1)}.

Indeed the missing relative weight is at most d times either selected mass by biregularity. The complementary rectangle has nonnegative actual edge mass, which supplies the last bound. The argument applies to arbitrary fractional selections by using the complements 1−f and 1−g in the two classes. Consequently every half has unordered energy at least (1/25)Σ_i L_p(s_i,s_i₊₁).

For fixed x,y the quantity L_p/p is nondecreasing for p>0. It is the maximum of 0, x−x(1−y)/p, y−y(1−x)/p, and x+y−1. We also need an opposite monotonicity. Set J_p(x,y)=L_p(x,y)−p(x+y−1)/2. When x≤y,

    J_p/(2p−1) = max{ p|x+y−1|/[2(2p−1)],
                      [p(x+1−y)/2−x(1−y)]/(2p−1) }.

Both terms are nonincreasing in p on p>1/2. For the derivative of the second displayed term, put z=1−y; then x+z≤1 and 4xz≤(x+z)²≤x+z. This is exactly the required derivative inequality. On the five-cycle Σ_i(s_i+s_i₊₁−1)=0, so the sum of J_p equals the sum of L_p at every p.

## One exact critical calculation

For p=5/8 one has

    min_{0≤sᵢ≤1, Σsᵢ=5/2} Σ_i L_{5/8}(s_i,s_i₊₁) = 5/16.

Here is the complete finite method used by `verify-c5-biregular-threshold.py`. At the critical value d=3/8, for x≤y, the rectangle formula is 0 if y≤d, p(x+y−1) if x≥p, and x(y−d) otherwise. For the latter comparison note x(y−d)−p(x+y−1)=(1−y)(p−x). Consequently the objective is quadratic on each comparison chamber formed by the order of the five s variables and the four reference levels 0,3/8,5/8,1.

The checker enumerates all ordered partitions of the five labeled sites, identifies dihedrally equivalent patterns and assigns the distinct free values to their open reference intervals or boundary levels. At most one value group is fixed to each reference level. On each face it writes the full affine gradient of the designated quadratic and the weighted sum constraint. It solves the rational stationarity system and evaluates the original maximum-of-four rectangle expression at every feasible nonsingular solution and every feasible completely fixed face.

For completeness, take a global minimum inside a relative open face of least dimension. Its constrained gradient is zero. If its stationarity system is singular and consistent, the homogeneous system has a nonzero direction in its free coordinates: a direction supported only on the Lagrange multiplier cannot solve the gradient equations. The free-coordinate direction preserves the sum constraint, and the quadratic is constant along its stationary line because its directional derivative vanishes there. Following that line to a boundary contradicts the choice of least dimension. Inconsistent systems have no such stationary point. Thus at least one enumerated point attains the global minimum. The exact check found 61 ordered-partition orbits, 2,753 face systems meeting the sum constraint, and 290 feasible stationary points with face multiplicity. The smallest original expression was 5/16. One minimizing vector is (0,1/2,1,0,1).

For p≥5/8 monotonicity of ΣL_p/p gives ΣL_p≥p/2. For 1/2<p≤5/8 monotonicity of ΣJ_p/(2p−1) gives ΣL_p≥5(2p−1)/4. Dividing by 25 yields the claimed energy bounds.

## Physical equality constructions

For any p, fully select two nonadjacent classes and select half of a third class adjacent to only one of those two. The energy is p/50. This uses nothing beyond the given block degrees, proving the asserted identity for every p≥5/8.

For p≤1/2 split each class into two equal parts and put edges only between opposite parts of neighboring classes, with relative density 2p inside those two rectangles. The first parts of all five classes form an independent half. For 1/2≤p≤5/8 make the two opposite rectangles complete and use relative density 2p−1 within each of the two same-label rectangles. Each block is biregular at p. Selecting all first parts has unordered energy (2p−1)/20. Fractional constant kernels implement these constructions at every real p. For rational p choose all subparts of the same suitable integer size; a prescribed rational-density biregular bipartite rectangle is realized by a union of cyclic perfect matchings. This proves the finite attainment assertion.

## Equality in sharp edge-edit stability

In `Exact-pentagon-stability-profiles.md` suppose 0≤δ≤10⁻⁴, β≥1/50−δ, and the given C₅ partition is missing unordered edge mass exactly 10δ. Its variation penalty forces all five class masses to equal 1/5. Each actual consecutive pair must have weight at least 2b, b=1/50−δ, by the two half probes involving that pair alone. Their sum is exactly 10b, so each pair has weight 2b.

Fix one endpoint class and completely fill it and the common nonneighbor of the pair. Any mass 1/10 taken from the other endpoint class now has actual cost at least b. The constant half selector there has exactly cost b. If the degree to the full endpoint were nonconstant on that class, a small signed perturbation of the constant half selector, moving mass from higher-degree to lower-degree vertices, would preserve its half mass and strictly reduce this cost. Thus degrees to the other class are constant. Swapping endpoints gives biregularity on both sides, in each pair, with common relative density p=50b=1−50δ. Conversely every balanced pentagon template whose five allowed blocks are biregular at this common density satisfies β=p/50 and has exactly 10δ missing edge mass, by the spectrum above. This characterizes all extremizers for the prescribed partition, including arbitrary admissible fine edge structure.

An additional direct order-chamber calculation in `verify-c5-regular-edge-deletions.py` checks Σs_i s_i₊₁−(1/4)Σmin(s_i,s_i₊₁)≥3/8. Its source contains the exact small linear solver shared by the critical-density replay. The all-index symbolic derivation is in `Odd-cycle-biregular-spectrum.md`.
