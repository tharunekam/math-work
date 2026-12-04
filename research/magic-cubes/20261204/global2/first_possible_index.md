# The first cyclic pivot with two positive neighbors of no larger height has index eight

Normalize the least root to one. Mark a horizontal axis root r>1 of maximum projective height among the four nontrivial axis roots of a putative nine-cube grid. On X³+Y³=r³−1 write R=(r,−1). Its two required vertical-axis neighbors s₁,s₂ give points (zᵢ,−sᵢ), sᵢ>1 and H(sᵢ)≤H(r), with all six roots distinct. Suppose the three points belong to one infinite cyclic subgroup and R=kG in it; we can choose k positive. Then k≥8. Conversely k=8 is attained by an actual rank-one rational six-root configuration, so this necessary condition on the marked pivot and its two incident neighbors is sharp. Completing a nine-root square still requires a fourth axis root compatible with both neighbors.

As established in global/full_grid_obstructions.md, a signed neighbor index n obeys n²≤2k²+4. Distinct positive neighbors have distinct absolute indices because negation exchanges the two Fermat coordinates, and only one sign can have its first coordinate positive and second negative. Using the parameter u=−X(G)/Y(G), scale to G=(u,−1). Write [j]G=(Uⱼ,−Lⱼ). Then r=Uₖ/Lₖ and s=Lₙ/Lₖ. In this computation only r>1 and s>1 are used. Thus exhausting all rational parameters leaves a valid necessary condition even if one discarded the original scaling sign. The two map degrees are k² and n²+k²−g²(1+ε), where g=gcd(n,k) and ε is one exactly when n/g≡k/g mod 3. The proof is in index16_family.md. A nondivisor |n| of k gives positive degree difference.

Indices k≤3 were excluded in global/full_grid_obstructions.md. For k=4 the half-index obstruction in half_index.md rules out |n|=2 without any rank assumption. At most one remaining neighbor can have |n| dividing k, namely |n|=1, so one nondivisor is necessary. The signed cases ±3, ±5, ±6 all satisfy the finite projective height bounds 5,4,2,1,1,1 respectively, by k4_bound.py with output k4_bound.log. The maxima give thirteen distinct rational generator parameters with positive pivot, just one with one admissible neighbor, and none with two. The independent reconstruction is in algebra2/index_four_verify.py.

## A divisor obstruction at index six

After excluding the half-index, the only proper absolute divisor indices at k=6 are 1 and 2. If both occur, let P be the physical sign of the first point. The second is necessarily 2P because negating its double would give positive second coordinate. In units in which P=(v,−1), positivity forces 1<v³<2. Then 2P has upper root (2v³−1)/(1+v³)<1, the lower root of P. Since the pivot has lower root strictly below the lower root of 2P, the common gap forces its upper root strictly below the upper root of 2P. Thus the normalized neighbor s of index ±1 exceeds the normalized pivot r in numerical value.

For m=6 and m=−6, at that signed generator P the primitive homogeneous pairs for Rₘ=Uₘ/Lₘ and Sₘ=1/Lₘ have the identical denominator form of degree 36. The only prime dividing either form pair's resultant, or its leading-coefficient gcd, is 3. For primitive rational parameters the maximal values of v₃(gcd(S pair))−v₃(gcd(R pair)) and its reverse are both exactly zero. The compressed polynomial-disk calculation below proves this, and sixth_divisors.py generates and checks the two forms without stored tables. Thus each pair has the same reduced denominator at every rational input. For r,s>1 this forces H(s)>H(r) whenever s>r. The two divisor neighbors cannot coexist. At k=5 and k=7 the sole possible proper divisor is already 1. So at each of 5,6,7 at least one nondivisor must occur.

## Joint bound for the nondivisor cases

Represent r and s by pairs of coprime integer homogeneous forms R=(R₀,R₁) and V=(V₀,V₁), primitive as pairs. At primitive integers (a,b), set g_R=gcd(R₀(a,b),R₁(a,b)) and analogously for g_V. Absolute values are understood in each gcd. Write T=max(|a|,|b|), D=deg(V)−deg(R)>0. For H(s)≤H(r), direct division of the two heights gives

    Tᴰ ≤ (g_V/g_R) · (||R(a/T,b/T)||∞ / ||V(a/T,b/T)||∞).

The finite factor is bounded prime by prime. Only primes dividing the resultant of V polynomials in the affine chart or both their leading coefficients can make a positive contribution. At each such p the primitive projective inputs are parametrized by (z,1), z∈Zₚ, and (1,pz), z∈Zₚ. In each chart compute the maximum of vₚ(g_V)−vₚ(g_R). For the pair of polynomial coefficients in each disk, remove the common p-content of its coefficients and record the difference of the two extracted exponents. Split into p residue classes. If the pair does not vanish simultaneously modulo p on a class, its residual exponent is identically zero there. For all remaining pairs replace z by j+pz and repeat. This recursion terminates since primitive coprime forms have no common zero over Qₚ and the integer input space is compact. All extracted integer quantities are exact. For each of these nondivisor cases the only possible positive-contribution prime is 3.

For the real factor use the two projective charts z∈[−1,1] and take the larger bound. On each subinterval, convert each polynomial to the Bernstein basis by exact rational binomial expansions. The sup norm of R is bounded above by the greatest absolute coefficient of either polynomial. For V, any component whose coefficients have one strict sign has absolute value bounded below by the smallest absolute coefficient. Use the greater of the available two bounds. Five midpoint subdivisions are always made and additional ones are made until a positive lower bound is obtained. Dividing the simultaneous real bounds on each subinterval and taking the maximum gives the real factor. Both finite and real factors are calculated exactly in joint_height.py. Floats in the logs summarize the real factor only. The integer height cutoffs are calculated directly from its exact rational value.

| k | Required nondivisor absolute indices | Maximal resulting H(u) | Positive parameters within bound | With one neighbor | With two |
|---:|---|---:|---:|---:|---:|
| 5 | 2,3,4,6,7 | 2 | 2 | 0 | 0 |
| 6 | 4,5,7,8 | 1 | 0 | 0 | 0 |
| 7 | 2,3,4,5,6,8,9,10 | 3 | 4 | 0 | 0 |

Each nondivisor is tested with both signs. After computing H(u) we enumerate primitive numerator and denominator pairs including negative u, then use the rational group-law maps to test every signed neighbor. The tested cube equality is verified by exact integer cube roots of numerator and denominator. Degenerate parameters 0,±1 and the infinite generator ratio give torsion or a singular cubic and cannot be a generator of the required group. The conclusions apply to a common cyclic subgroup within a higher-rank group as well as the full rank-one case.

## Reproduction

From cube-research/global2 execute the following.

    python k4_bound.py
    python sixth_divisors.py
    python joint_height.py 5
    python joint_height.py 6
    python joint_height.py 7

The exact attaining seed and the residual fourth-axis conditions are in low_index_families.md.
