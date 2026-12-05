# Quartic and quintic interpolation on the entire five-input family

**Theorem.** Fix any positive integer t with s² = 33t² + 46t + 17, s > 0. For Sadowski’s triple (1, 12t+7, 12t²+19t+8), take the five original positive square-producing inputs and the input zero in FiveMarkConic.md. Interpolate a polynomial of degree at most four through any five distinct signed marks, or a polynomial of degree at most five through all six. Every positive integer intersection of its graph with the square-root curve has one of the five original abscissas. Both the parameter and the candidate input are unrestricted.

There are 96 quartics and 32 quintics up to reversing every sign. The earlier cubic computation covers all 120 signed cubics through four distinct marks. The general existence of a triple with six positive square-producing inputs remains open.

## Exact residuals

Write F(x) for the product of the three affine factors. For each interpolant q divide q²−F by its prescribed linear factors. Clear denominators over the rational parameter m=(s−2)/(t+1) and take primitive coefficients in Z[m]. The two residual tables give degree at most three and four in x. The FLINT generator checks each full interpolation identity. A separate BigInt implementation computes the Lagrange polynomial in the coordinate z=Dx, divides by monic factors in z, substitutes Dx, strips polynomial content and compares the result coefficient by coefficient for all 128 rows.

## Isolating the simple branches

Put g=m²−33, where m=u/v is in lowest terms. Then δ=u²−33v² is a negative divisor of 32, 0<m<√33 and |m−√33|<7/v². For a simple root on a Newton-polygon edge of integer slope h≥0, lifting modulo powers of g provides an explicit center

    A(m) = g^(−h) Σ[j=0..h] (a_j + b_j m) g^j.

Let L be 32^h times a common denominator of the coefficients. For every j<h the scaled term has integral value since m/g^k = u v^(2k−1)/δ^k for k≥1. Consequently LA(m) differs from an integer by b m, where b=L b_h is an integer. If b=0, a radius of 1/(2L) can contain an integer only at the center itself. The residual at the center is certified nonzero unless it is an identified original section. If b≠0, the distance from b√33 to the nearest integer is at least 1/(12|b|+2), by the nonzero norm of the difference. At v²>14|b|(12|b|+2), the radius 1/[4L(12|b|+2)] excludes integers throughout the interval centered at A(m).

A signed pseudo-remainder Sturm chain counts all roots above 1/2. Evaluation at interval endpoints certifies sign changes and disjointness. The 74 quartics and eight quintics treated entirely this way required 598 finite parameter tests in the first implementation.

## The 46 quadratic clusters

The remaining 22 quartics and 24 quintics each have two real roots of order 1/g on a single conjugate branch pair. A degree-two auxiliary function controls both roots. Take d=4 and integer polynomials p₀,p₁,p₂ with deg pⱼ≤2(d−j). Put

    E(m,x) = Σ[j=0..2] p_j(m) x^j / g^(d−j).

At integral x the quantity 32^d E is integral, since each m^i/g^k has scaled value u^i v^(2k−i)/δ^k with 0≤i≤2k. The three pⱼ are computed as follows. Change variables to y=gx and lift the quadratic edge factor B(y) so that it divides the transformed residual modulo g^(d+1). Reduce Σ pⱼy^j modulo B and g^(d+1). Vanishing of both polynomial remainder coefficients imposes at most 20 rational homogeneous linear conditions on 21 coefficients. The kernel supplies explicit nonzero pⱼ in each certificate.

Let N=g^d E and Q=g^(2d)−32^(2d)N². On (1/2,1/g²) the Sturm–Tarski query for Q equals the total number of distinct roots of the residual there. At every such root |32^d E|<1. A separate polynomial remainder chain proves the residual and N have no common zero for the certified large parameters. Hence these roots have nonintegral abscissas. Beyond 1/g² each positive root is isolated by the earlier simple-branch test. The first implementation checks another 568 finite parameters for these 46 constructions.

## Independent verification by specialization and continuity

The second verifier uses the proposed interval centers and integral auxiliary functions as candidates. It squarefrees each residual and computes its discriminant, leading coefficient, endpoint specializations and, in the cluster cases, the three resultants against N and 32^dN±g^d. It checks 1,740 guard polynomials in total, including interval-ordering guards. After stripping powers of g it certifies nonvanishing on an explicit rational neighborhood of √33 by a positive-coefficient test in the Bernstein basis. A separate ordinary rational Euclidean Sturm calculation at one interior sample proves the required real-root counts and inequalities. The leading coefficient and discriminant prevent changes of degree or collisions in this interval. The endpoint values and resultants prevent roots from crossing the tested boundaries. The candidate functions therefore give the certified exclusion throughout the interval. The lattice argument applies at every sufficiently large primitive Pell parameter.

At the remaining parameters this verifier uses the different Pell unit 1057+184√33, factors the specialized residuals over the integers and verifies the factor products. All 1,077 row-and-parameter tests yielded only original positive abscissas. Both verifiers check their finite ranges independently; the different bounds give different counts. The numerical programs use exact arithmetic throughout. This is a computer-assisted arithmetic proof. A full Lean formalization of the family classification is still open.

Run the following in the directory with python-flint, SymPy and Node available. Remove a previous higher-independent.jsonl cache for a fresh run of the second verifier.

    node rebuild_higher.cjs
    python conic_branches.py 5
    python conic_branches.py 6
    python conic_clusters.py 5
    python conic_clusters.py 6
    python check_higher.py

[Problem and original construction](https://mathoverflow.net/questions/511399)
