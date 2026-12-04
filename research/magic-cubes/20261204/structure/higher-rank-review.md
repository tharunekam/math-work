# Independent audit of the fixed-z Mordell–Weil search

The corrected finite search covers 34,897,720 nonzero coefficient vectors up to a common sign. There are 16 rank-three curves with each coefficient of magnitude at most 65, and 5 rank-four curves with bound 25. The counts per curve are (131³−1)/2 and (51⁴−1)/2 respectively. PARI recorded equal lower and upper ranks, with trivial rational torsion, in rawbasis.log. All 21 eclib saturation records in saturate-dual.log report success 1, change index 1, and an empty list of incomplete primes. This certifies the supplied bases subject to the arithmetic software. An unbounded coefficient, another specialization, or a completion outside the two-reflected-chord construction is outside this finite result.

Fix a specialization z. For u=t³ write the original missing-cube condition as W³=f(u), where

    f(u) = −(17u³+129u²+69u+1)z³ − 3(1−u)³z²
           + 3(u²+10u+7)(1−u)z − (1−u)³.

The simultaneous square condition is y²=u z²+(u−1)/3. Put H=f′²−3f f″/2, a polynomial of degree at most two. The binary cubic covariant gives X=4H/W² on the 3-isogenous Mordell target. With G=2f′H−3fH′ its other coordinate is Y=4G/W³. The identity Y²=X³−432disc(f) holds there. A target subgroup point alone supplies only a necessary condition for a rational lift. For finite X, all rational affine preimages u occur among the rational roots of X³ f²−64H³. One must still test both cubes and the conic square. A rational point mapping to a target of either sign has the same X, so searching one coefficient vector up to simultaneous negation is sufficient when all rational roots of this eliminant are tested. The zero vector maps to the target identity. A positive completion has W≠0 and finite rational u, hence its rational target is finite.

I found and reported a missing projective case in the original modular sieve. A finite rational u can have negative valuation at a sieve prime p. Its source reduction at infinity is [1:w:0] with w³ equal to the leading coefficient a of f; its target X is finite and can be 4(b²−3ac)/w² for f=a u³+b u²+c u+d. The original code only included finite reductions of u. A blanket allowance for the target identity did not cover this case. The subsequent patch in fullbasis.cpp adds these X, conservatively before any conic test there. Independent enumeration found 635 additional finite target residues on 213 of 921 good parameter-prime pairs. The full coefficient search was rerun with that patch.

For a finite source reduction with W=0, squarefreeness implies H=f′²≠0 so the covariant maps to the target identity, which is accepted. The code skips primes with vanishing leading coefficient, singular reduced target, bad parameter or generator denominator, or a nonunit scale. The remaining primes are greater than 3. Their X transformation X=k² Xmin+r is reversible. On y²+a₃y=x³+b₀ the short-model coordinate is y+a₃/2. I inspected the C++ group law and independently recomputed rational target points with PARI's general-Weierstrass group law directly on (a₃,b₀), using the independent formula above for H.

There is exactly one surviving coefficient vector in each of the 21 fibers. For each, the degree-at-most-six eliminant has exactly one distinct rational root, u=1. The cube and square tests at u=1 pass but the normalized core repeats. No candidate in these coefficient boxes yields a positive distinct grid.

Reproduce the two independent checks from the workspace root:

    python cube-research/structure/review_source_infinity.py cube-research/elliptic/dual-independent-basis.txt
    python cube-research/structure/check_mw_survivors.py cube-research/elliptic/dual-independent-basis.txt cube-research/elliptic/fullbasis.out

Logs are projective-mw-audit.log and mw-survivor-check.log in this directory. The external arithmetic and finite enumeration have no Lean formalization here.

An independent direct height scan, quotient_points.cpp, ran on all 300 normalized core-norm parameters t of reduced height at most 149 satisfying 1/4<t³<1, crossed with every signed nonzero z of reduced height at most 2400. The program checked 2,101,600,200 pairs and found 14 exact quotient points, all on the two known split sections of square t. The exact rows are in points149-2400.tsv. This latter search imposes no coefficient-box assumption.

## Independent finite-field audit of the weighted rank-four seed

The separate weighted_seed_sieve.cpp uses E:y²=x³+16D² and four independent translations. The pivot plus their coefficient sum must have a Y-coordinate whose difference from the pivot's Y, divided by the reference difference, is a rational cube. Good primes with a zero reference denominator are skipped; vanishing numerator and the identity are retained conservatively. For a nonintegral point at a good prime, its projective reduction is the identity. The fourth-index width is 2H₄+1 and may differ from the first three widths.

I independently implemented the group law in Jacobian coordinates. For the real input model, all 3,817,080 allowed-table entries matched over all 42 good primes through 523. The 3,393,684 coefficient partial sums matched the actual left/right indexing for H=H₄=100. A second test with H=5, H₄=3 checked another 8,316 partial sums and the same full allowed tables. Results are in weighted-tables.log. This checks all finite lookup data for the 201⁴=1,632,240,801 four-index scan. The three exact survivors are (0,0,0,0), (0,1,0,0) and (1,0,0,0): the pivot and the two known columns.

The seed is a true six-distinct positive control. Its three pairs of roots are (1,4/3), (1/9,10/9), (61/42,23/14), and cubing gives the same positive difference 37/27 on all three rows. The exact weighted model and control are in algebra/weighted_seed_model.txt and algebra/weighted_seed_control.py. To reproduce the independent table checks:

    g++ -std=c++17 -O3 cube-research/structure/check_weighted_tables.cpp -lgmpxx -lgmp -o cube-research/structure/check_weighted_tables
    cube-research/structure/check_weighted_tables cube-research/algebra/weighted_seed_model.txt 100 100 42
    cube-research/structure/check_weighted_tables cube-research/algebra/weighted_seed_model.txt 5 3 42
