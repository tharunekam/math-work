# Least common multiples of disjoint five-term intervals

**Theorem.** For nonnegative integers n and m with m≥n+5, let M(s,5) be the least common multiple of s+1,s+2,s+3,s+4,s+5. Then M(n,5)≠M(m,5).

This is the complete length-five case of [JSP-000550 / Erdős 677](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/677.lean). There is no computational upper bound on n or m in the theorem. Its proof combines a kernel-checked reduction, arithmetic geometry, rigorous real enclosures, and finite integer certificates. It is not a complete Lean proof or a resolution of the arbitrary-length conjecture.

## Reduction to seven cases

Let x=n+3, y=m+3, F(t)=t(t²−1)(t²−4). The products of the two intervals are F(x) and F(y) and y−x≥5. The product divided by its LCM is one of 2,4,6,8,12,24, as proved in IntervalDefect.lean. A collision and strict product increase force r=F(y)/F(x)>1 to be a ratio of two allowed defects, hence exactly one of the seven rows below. The formal theorem five_collision_equations checks this list, including numerator/denominator orientation.

| r | Result used to exclude a disjoint collision |
|---|---|
| 4/3 | The LCM-compatible rational-direction descent leaves t=18/17 or t=6. The integral lift forces (x,y)=(17,18) in the first case and is impossible in the second. |
| 3/2 | All positive product centers x≥3 are classified; the only pair is (12,13). |
| 2 | All positive product centers x≥3 are classified; the only pair is (7,8). |
| 3 | The full Jacobian modulo four and the local conditions at 2 and 3 exclude every equal-LCM pair of this ratio, even overlapping pairs. |
| 4 | There is no positive product pair with x≥3. |
| 6 | The only positive product pairs with x≥3 are (3,4) and (5,7). |
| 12 | The only positive product pair with x≥3 is (5,8). |

Every surviving pair in the table has y−x≤3, or in the 4/3 row gap one; none can have gap at least five. This proves the theorem. The rows for 3 and 4/3 are statements about the collision-compatible candidates and do not classify arbitrary binomial equations for those ratios.

## Why the last five rows with product classifications are exhaustive

For r=u/v in lowest terms, vF(y)=uF(x) implies, with t=y/x,
    
    (v t⁵−u)x⁴ − 5(v t³−u)x² + 4(v t−u)=0.

Consequently z=2(vt⁵−u)x²−5(vt³−u) satisfies z²=9v²t⁶+16uvt⁵−50uvt³+16uvt+9u². SignedQuinticQuotient.lean formalizes this identity over the rationals and the quadratic test on each scaled direction. In the original positive integer problem, the rational point approaches one *specified* real point with t=(u/v)^(1/5). The Abel integral from that point has both coordinates O(1/x²), with explicit constants proved separately for each r.

The Jacobian of the sextic and its rational divisor controls produce a fixed real logarithm relation with a nonzero pole coefficient. Its rational Mordell–Weil rank is four (r=2), five (r=3/2 or 4), or six (r=6 or 12). A trace obstruction shows that the algebraic pole divisor cannot be a rational divisor plus torsion. With the Jacobian geometrically simple this verifies the required nonperiodicity hypothesis of Gaudron's explicit lower bound. Each packet gives the numerical upper bounds for the Faltings height, Kummer heights, discrepancy, inverse real period matrix and polarized logarithm norms. At ratio 12 the proof used here allows an unknown subgroup index, with certified bound <10^31; it retains this multiplier in the upper bound for the small logarithm. A second argument gives a weaker terminal cutoff using entirely algebraic height comparisons. One does not assume the index is one.

The explicit initial bound is too large for a search. Two successive *integer* lattices reduce it. The real entries are proved by interval integration, rounded outward, and appended to identity matrices. The saved unimodular change of basis and successive leading Gram determinants give lower bounds for every nonzero lattice vector. Thus a large x contradicts the small Abel integral; repeated once with the smaller coefficient bounds, this puts every solution below the finite limits in the table. All logarithms, periods and coordinates in a given row refer to that same signed curve and the same order of divisor controls.

| r | Real decimal places at the large step | Lattice scales (binary exponents) | Proved upper bound on x | Primitive directions in final Farey enumeration |
|---|---:|---|---:|---:|
| 3/2 | 18,000 | 48,000; 80 | 10^11 | 1,377 |
| 2 | 8,500 | 28,000; 384 | 10^47 | 6,538 |
| 4 | 18,000 | 48,000; 208 | 10^28 | 3,830 |
| 6 | 23,000 | 60,000; 208 | 10^28 | 3,799 |
| 12 | 23,000 | 60,000; 720 | 10^105 | 14,410 |

Each last search uses the same elementary exact procedure (root/arch-height/farey.py). Monotonicity gives 1<t<2. The displayed product equation and the derivative of t⁵ give |t−(u/v)^(1/5)|<22/x² for every x≥3 and every ratio in the table. A rational bracket proved by fifth powers and a dyadic denominator partition isolate a thin slope strip. A Farey mediant recursion enumerates every reduced fraction in the strip up to the appropriate denominator bound; consecutive determinant-one fractions cannot contain a fraction with denominator below the sum of their denominators. For each direction t=p/q write (x,y)=(dq,dp). The equation becomes a quadratic in U=d²:

    (v p⁵−u q⁵)U² − 5(v p³−u q³)U + 4(v p−u q)=0.

Its leading coefficient is nonzero for these ratios. An integer discriminant square, exact divisibility, and an integer square test on U enumerate every scale, with the original equation verified on each survivor. For r=2 an independently written continued-fraction lattice enumeration gets the same solution from a narrower list of 1,500 directions.

## Evidence and scope

The integral 4/3 and 3 proofs are in rank-four/README.md and ratio-three/README.md in the worker's packet. Checkpoints 23 and 24 give the complete 2 and 3/2 arguments respectively. Checkpoint 25 gives the remaining three cases, with the bounded-index proof for 12, all scripts and checker receipts. Timeouts and exploratory calculations are not used as mathematical evidence. The full statement still quantifies over all positive interval lengths k. Neither the fixed-length result nor a research-repository merge is an official Justin prize submission or acceptance.

Primary references: [original formal statement](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/677.lean), [Gaudron, explicit logarithms, Theorem 3.1 and Eq. (14)](https://www.numdam.org/article/ASENS_2006_4_39_5_699_0.pdf), [Pazuki, theta and Faltings heights](https://pazuki.perso.math.cnrs.fr/index_fichiers/Theta%20Height%20and%20Faltings%20Height%20BSMF2012.pdf), [Danesh and Bianchetti, preceding length-three and length-four cases and structural results](https://doi.org/10.14445/22315373/IJMTT-V72I9P101), [Monsky and others on the doubled fifth binomial question](https://mathoverflow.net/questions/128036/solutions-to-binomn5-2-binomm5).
