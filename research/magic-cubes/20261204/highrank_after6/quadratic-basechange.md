# Quadratic covers of the moving (1,4,16) parameter

Keep the notation of ../highrank_next/generic-rank-1416.md, so E′:Y²=X³+16D(u)² has full Mordell–Weil rank three over Q(u). Let f(u) be the squarefree polynomial model Z³=f(u) of the cubic constant-curve cover H. Its degree is 1350, its constant coefficient is nonzero, and f belongs to Q[u³]. The following test searches for quadratic parameter covers that introduce a fourth independent direction.

Let h be linear or separable quadratic over Q and coprime to f. For c∈Q× define Z_c by w²=c h(u). Every degree-two rational reparametrization corresponds to a divisor of this form: the two geometric branch points give a binary quadratic over Q, and a rational reparametrization in particular requires its conic Z_c to be rational. The test applies to all c, including conics without a rational point. The compositum curve C_h has equations z³=f(u), w²=h(u), and Galois group μ₃×μ₂ after extending constants. The normalized curves have good reduction at any p>3 where f is full degree and squarefree, the two projective branch points of h remain distinct, and they miss the branch locus of f. This includes reductions where an ordinary, unbranched point of the first cover is at infinity.

A new independent section over Q(Z_c) gives a morphism from C_c to E₀:y²=x³+16, as in the natural-rank proof. Subtract its conjugate under w↦−w. The result is a nonconstant anti-invariant morphism: otherwise their difference is a constant equivariant map, hence one of the three flexes, so a nonzero multiple of the initial point would already be invariant. The Prym variety A_h, the anti-invariant factor of J(C_h) up to isogeny, thus admits a nonzero homomorphism to E₀ over Q(√c). This follows on identifying C_c with C_h after the same constant extension, and factoring the map on Jacobians through its anti-invariant summand. The argument uses the Mordell–Weil rank, so allows finite-index changes in the lattice at this stage.

At a good ordinary prime p≡1 mod 3 of H,C_h,E₀, a prime of Q(√c) above p has residue degree one or two. Specialization of the quotient gives E₀ as a factor of A_h over F_{p²}, even if p ramifies in Q(√c). If α is the unit Frobenius root for E₀, a Frobenius root λ of A_h must satisfy λ²=α² in characteristic zero. In particular λ=±α, reducing modulo p to either sign of a_p(E₀). Thus invertibility of both sign-shifted Cartier operators on the full anti-invariant space at ONE p excludes a new section simultaneously for every constant squareclass c.

## Exact anti-invariant calculation

The anti-invariant regular differentials of C_h have basis

$$
 u^j\,du/(z^k w),\qquad k=1,2,\quad 0\le j\le450k-1.
$$

At the finite branch points of f and h, the orders contributed by du are respectively two and one and cancel the possible poles. For degree-two h the expressions at infinity have order 450k−1−j. For degree-one h the order is 900k−2−2j, since infinity has ramification index two. The bounds coincide. The two branch fibers of C_h→H contain three points each, so the genus is 2·1348−1+3=2698. The displayed independent forms number 1350, the genus difference.

For each k, the (i,j) entry of the Hasse–Witt transpose in the corresponding Cartier basis is the coefficient of $u^{p(i+1)-1-j}$ in $f^{k(p-1)/3}h^{(p-1)/2}$, with out-of-range terms zero. This follows directly by pulling out the inverse pth powers of z^k and w before applying Cartier to the resulting polynomial differential. Here i,j are zero-based. In a prime field the characteristic polynomial of Cartier records the Frobenius unit roots modulo p with algebraic multiplicity. Each calculation below requires only the two shifted matrices to have zero nullity. The 450- and 900-dimensional blocks both have to pass.

For all c, the following nine h have rank exactly three. Entries give one prime where **both signs on both blocks have zero nullity**. The full GP output is quadratic_cartier.log; the companion GP script reduces the actual rational polynomial model, factors it, checks disjointness and computes the ranks.

| h | Certifying prime |
| --- | ---: |
| u | 19 |
| u−1 | 31 |
| u+1 | 19 |
| u(u−1) | 31 |
| u(u+1) | 19 |
| u²−1 | 19 |
| u²+1 | 43 |
| u²+u+1 | 19 |
| u²−u+1 | 19 |

Together with the saturation under rational base change and the all-index compatibility theorem in ../highrank_next, these rational pullbacks admit no generic compatible third column. The calculation bounds the rank over the indicated quadratic function fields, and does not bound the entries of a numerical fiber at one rational parameter.

## Either coordinate already invariant

There is a consequence for base changes of arbitrary degree. Suppose u=φ(s) is any nonconstant rational change and a point S on E′ over Q(s) has X(S)∈Q(u³). Then its square ordinate Y(S)²=X(S)³+16D² belongs to Q(u³). If Y(S) is zero then both coordinates already descend. Otherwise the intermediate curve obtained by adjoining the square root is geometrically rational, since it is dominated by the s-line. Odd valuations of a member of Q(u³) away from 0,∞ occur in triples under rotation u↦ωu. A nontrivial quadratic cover of a rational line with a geometric genus-zero source has exactly two branch points. Since the branch count is even, a nonempty such triple would force at least four. The only possible branch set is therefore {0,∞}. In that case Y(S)²=c u q(u)²; this follows by factoring the divisor over Q. In the unbranched case its square class is constant, and a nonsquare constant cannot acquire a square root in Q(s). Consequently S already belongs either to E′(Q(u)) or to E′ over Q(u)(√(cu)). The first row of the table proves it is in the original rational span and the general base-change saturation theorem then puts it in the original group.

If Y(S)∈Q(u³), then X(S)³ belongs to Q(u³). Its cubic radical branches away from 0,∞ in triples, and never at those two points since their valuations are multiples of three. The genus-zero condition thus forces it to be a cube already over Q(u), by the corresponding cubic argument in ../highrank_next/all-index-1416.md. This includes X(S)=0 directly. Hence any independently new section after any rational change must move both coordinates outside Q(u³).

## All residue classes of branch divisors

A binary quadratic [a:b:c] represents h(u)=a u²+b u+c up to scalar, recording the geometric pair of branch points. Repeated roots are excluded. The projective height is the largest absolute coefficient of the primitive integral triple. The script branch_sieve.py tests all such triples through a chosen height, keeping both squareclass signs at every elimination. At primes with discriminant zero or common branch points, the candidate is retained.

To reduce the number of 450- and 900-dimensional matrices, the branch divisors are grouped by u↦ωu and u↦1/u modulo p. The cubic cover is invariant under the first map because f∈Q[u³]. For the second, the script checks $u^{1350}f(1/u)=\pm f(u)$ directly at each prime, and either sign is a cube. Thus the cubic cover, including its twist, is preserved. Under the same change h transforms up to rational square and constant. The test uses both signs of the elliptic trace and is invariant under that constant quadratic twist. Projective normalization may move a finite branch point to infinity, which is accounted for in the binary quadratic representation. The orbit tables record the two nullities on each block in the order +a,−a; four minus ones mark a collision. Computations can be resumed from the tables. Any surviving residue test, at any number of primes, on its own gives no extra rational section.

The weighted blocks certify rank three for every c for each of the 6,321 primitive projective branch divisors of height at most 12. The successive numbers of unclassified divisors are 2,302, 1,208, 514, 206, 81, 24, 6, 4 and 0 at p=19,31,37,43,61,67,73,79,97, respectively. See branch_sieve_H12.log and branch_residues.

## A smaller necessary curve for a third column

Put \(d_{14}=L_4^3-1=U_4^3-u^3\), whose equalities follow from the common first-to-second-column gap. Two entries of any prospective new column form a point \((z_4,-z_1)\) on the pair curve \(X^3+Y^3=d_{14}\). The third root obeys \(z_{16}^3=z_1^3+L_{16}^3-1\).

If the pair point were already defined over Q(u), the third cube would also belong to Q(u). A nontrivial real cube root cannot have degree two over Q(u): a reducible cubic \(T^3-b\) has a rational root, and its other roots differ from it by a nonreal cube root of unity. The field Q(s) of a rational reparametrization is formally real. A third column over a quadratic rational extension that descends on the pair therefore descends entirely, and is excluded by the complete natural-family result for any genuine new column.

In fact a non-descending pair point over Q(s) gives a nonconstant anti-invariant morphism and must give extra rank. The cubic constant-curve cover of \(d_{14}\) has genus 40, so it stays connected after any rational change of u. Torsion on the constant Fermat elliptic curve over a geometric function field is constant. The diagonal order-three twist rotation fixes only the three flexes at infinity; exactly one is rational, namely the identity [1:−1:0]. The only rational torsion on the pair curve is consequently the identity. Subtract the quadratic conjugate of a new pair point: a zero difference would put the point in Q(u), and a torsion difference is necessarily zero. A nonzero difference thus gives the required extra anti-invariant elliptic quotient.

The cubic cover of \(d_{14}\) has squarefree model of degree 42 in u, with every branch exponent one. An explicit polynomial in the cube class of \(d_{14}\) is

\[
\begin{split}
 f_{14}=9&(u^6-u^3+1)
 (u^4-2u^3+u+1)(u^4+u^3-2u+1)(u^4+u^3+3u^2+u+1)\\
 &\cdot(u^{12}+u^9+6u^6-14u^3+7)(7u^{12}-14u^9+6u^6+u^3+1).
\end{split}
\]

The explicit doubling formula gives \(d_{14}/f_{14}\) as \(u^3\) divided by the cube of the four-factor denominator of \(L_4\). The GP code computes its own reduced scaling from the rational model, preserving the cube class. The squarefree polynomial belongs to Q[u³] and is reciprocal. The target constant Fermat cubic has Weierstrass equation \(y^2=x^3-432\). At p=31 the original cover's Cartier multiplicities for the target unit root are \((0,0,0;1,0,1)\), giving rank at most two. Two known points \((L_4,-1)\) and \((U_4,-u)\) are independent. Under \(u\mapsto\omega u\) preserving a cube root of \(d_{14}\), the first map to the constant Fermat cubic is fixed, while the second is multiplied by the nontrivial order-three endomorphism. Both maps are nonconstant, so applying this action to any integral relation forces both coefficients to vanish.

The same double-cover calculation uses the anti blocks of sizes 14 and 28 for this pair. The sources and raw orbit data are rowpair_rank.gp, rowpair_rank.log, rowpair_branch_search.py, rowpair_residues and rowpair_search_H80.log. The finite branch tests cover **every one of the 1,732,817 primitive projective separable binary quadratics of height at most 80**, and every constant squareclass for each. At every good prime eliminating a branch pair, both signs are invertible on both small anti blocks. The counts after each prime are:

| p | Branch divisors still possible |
| ---: | ---: |
| 13 | 996,194 |
| 19 | 601,500 |
| 31 | 209,453 |
| 37 | 58,332 |
| 43 | 6,805 |
| 61 | 2,214 |
| 67 | 794 |
| 73 | 251 |
| 79 | 104 |
| 97 | 6 |
| 103 | 0 |

It follows that no quadratic rational reparametrization of the moving (1,4,16) family in this projective branch-height range supplies a new generic third column. At height 80 the argument proves no new direction for the (1,4) row-pair curve itself; it implies the nine-root obstruction through the third cube-root descent above. The independent bound proving that the weighted rank itself stays three covers height 12. Neither argument excludes an isolated rational specialization or bounds branch-divisor heights outside its stated range.
