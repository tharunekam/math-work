# Completing a square rectangle by rational interpolation

Let $c_1,\ldots,c_5$ be distinct rational column labels and let $f(X)=\prod_j(X+c_j)$. A represented row $t$ has $t+c_j\in\mathbf Q^2$ for every $j$, with zero included. It supplies a point $(t,Y)$ on $Y^2=f(X)$ for either sign of the product of the five rational roots. This note gives sufficient conditions for an actual fifth row and an exact unrestricted search for a missing fifth column satisfying the first two conditions. The results are paper proofs and separately checked integer/rational computations.

## Quadratic completion and zeros

Suppose $t_1,\ldots,t_4$ are four distinct represented rows. Choose the signs $Y_i$ at those rows. A quadratic or lower polynomial $g$ with $g(t_i)=Y_i$ exists exactly when
$$\sum_{i=1}^4\frac{Y_i}{\prod_{k\ne i}(t_i-t_k)}=0.$$
This is the cubic coefficient of the Lagrange interpolant. Write $g_2=[X^2]g$. Then
$$f-g^2=\prod_{i=1}^4(X-t_i)(X-w),\qquad w=g_2^2-\sum_jc_j-\sum_it_i.$$
The identity follows from the four roots, monicity and the coefficient of $X^4$. At $X=-c_j$ it gives
$$g(-c_j)^2=(w+c_j)\prod_i(t_i+c_j).$$
If all four factors on the right apart from $w+c_j$ are nonzero, their product is a nonzero rational square, so $w+c_j$ is a square. If $t_a=-c_j$, then $g(-c_j)=0$, and $(f-g^2)'(-c_j)=f'(-c_j)\ne0$. This branch root is simple. Differentiating the displayed factorization gives
$$f'(-c_j)=(w+c_j)\prod_{i\ne a}(t_i+c_j).$$
The represented row $t_a$ makes $f'(-c_j)=\prod_{k\ne j}(c_k-c_j)$ a nonzero rational square. Thus this case also gives a square. The value $w$ can coincide with an earlier nonbranch row, in which case its multiplicity in the quintic is two. Comparing four rational numbers decides whether $w$ supplies a fifth distinct row.

For five distinct represented rows and five distinct columns, choose a common positive denominator $L$ of all 25 square roots. The integer sets $\{L^2(t_i-\min t)\}$ and $\{L^2(c_j+\min t)\}$ are nonnegative and have five elements each. The second set consists of integer squares by construction. Entries of the first are differences between two integer squares using one fixed column. Their 25 sums are the squares of the scaled rational roots.

## Squareclasses and rational quotients

At a branch $b=-c_j$, define the coordinate squareclass of a point with abscissa $t$ by $\delta_j(t)=[t-b]$ if $t\ne b$, and $\delta_j(b)=[f'(b)]$. Brackets mean classes in $\mathbf Q^*/\mathbf Q^{*2}$, including the real sign. A rational point gives a represented row if and only if every class is trivial. At a branch, the coordinate with $t=b$ has zero sum, and the product of the other four sums is its replacement $f'(b)$.

More generally, suppose $g,h\in\mathbf Q[X]$ are coprime, $h\ne0$, and all roots $s$ of $fh^2-g^2$ are rational, counted with multiplicity. For each $j$,
$$\prod_s\delta_j(s)=1.$$
Indeed the leading coefficient $B$ is a positive rational square in odd degree (the leading term of $fh^2$) and a negative rational square in even degree (the leading term of $-g^2$). The two degrees have opposite parity. Evaluating at $b=-c_j$, when $g(b)\ne0$, gives the class of $(-1)^{N+1}g(b)^2/B$ for the product over all $N$ roots, which is trivial. If $g(b)=0$, coprimality gives $h(b)\ne0$ and the derivative is $f'(b)h(b)^2\ne0$. The root $b$ is simple. After replacing its zero factor by $f'(b)$, the product has the class of $(-1)^{N-1}f'(b)^2 h(b)^2/B$, also trivial. This proof permits arbitrary multiplicities at nonbranch points.

Consequently one residual rational root is represented whenever the products of the prescribed point classes are trivial in all five coordinates. For two residual roots, the product of their classes is fixed. A double residual always has trivial product even when its single abscissa has nontrivial classes; each distinct abscissa must still be tested. A rational residual equal to a previously represented input adds no fifth distinct row.

For reduction with irreducible intermediate factors, replace a monic polynomial $U$ by $U_1$, the monic associate of $(f-V^2)/U$, and replace $V$ by $-V\bmod U_1$. This retains $U_1\mid f-(-V\bmod U_1)^2$. At $b=-c_j$ the class supplied by $U$ is $[(-1)^{\deg U}U(b)]$ if $U(b)\ne0$. If $U(b)=0$, it is $[(-1)^{\deg U-1}f'(b)U'(b)]$. The same evaluation and derivative identities give identical classes for $U$ and $U_1$, without requiring rational roots of either intermediate polynomial.

These split-curve formulas are elementary instances of hyperelliptic divisor reduction and descent. General references include [the SageMath divisor-reduction documentation](https://doc.sagemath.org/html/en/reference/arithmetic_curves/sage/schemes/hyperelliptic_curves/jacobian_morphism.html) and [Poonen and Schaefer on explicit descent](https://math.mit.edu/~poonen/papers/descent.pdf).

## Solving for the fifth column of a four-by-four

Fix four distinct rows $t_i$ and four distinct columns $c_j$ with all 16 sums squares. Put $M_i^2=\prod_{j=1}^4(t_i+c_j)$ and $d_i=\prod_{k\ne i}(t_i-t_k)$. For a prospective fifth column $C$, define
$$A_i=(C+t_i)M_i^2/d_i^2,\qquad H=A_1+A_2-A_3-A_4.$$
Every completion from the quadratic criterion satisfies
$$P(C)=\big(H^2-4(A_1A_2+A_3A_4)\big)^2-64A_1A_2A_3A_4=0.$$
To see this, move two signed radicals to either side of their zero sum and square twice. Conversely we enumerate every rational root of $P$, check the four sums with $C$ individually, and evaluate every admissible sign choice directly. The degree is at most four. In the rational function field the classes of the four distinct linear polynomials $C+t_i$ are independent, by their valuations at the four simple zeros. The signed linear combination of their geometric square roots cannot vanish identically unless all coefficients vanish. At most one input row can contain a zero entry, because all 16 sums are nonnegative and the four rows and columns are distinct. Thus the radical norm and $P$ are nonzero.

For a second sufficient condition choose a marked row $a$ at which $\prod_j(a+c_j)\ne0$, and let $L_i$ be the Lagrange polynomials for the four marked rows. Require the cubic interpolant $g$ to be tangent to $Y^2=f(X)$ at $a$. For $C\ne-a$ this is $g'(a)=f'(a)/(2Y_a)$. Put $s=L_a'(a)-\tfrac12\sum_{j=1}^4(a+c_j)^{-1}$. The same eliminant applies with the quadratic radicands
$$A_a=M_a^2\big((C+a)s-\tfrac12\big)^2,\qquad
A_i=M_i^2 L_i'(a)^2 (C+a)(C+t_i)\quad (t_i\ne a).$$
These follow by multiplying the tangency equation by $C+a$, then removing a common square-root factor. The eliminant has degree at most eight. Equivalently one may apply the independence argument to the uncleared radicands $C+t_i$ and rational-function coefficients. An actual new column cannot permit tangency at a branch since $f'(-c_j)\ne0$. Every retained parameter is checked with the exact derivative equation, which also handles accidental degeneracies at old columns.

With $g_3=[X^3]g\ne0$ and $g_2=[X^2]g$, $f-g^2$ has the four marked roots with a second occurrence of $a$. Its sixth root is
$$w=(1-2g_3g_2)/g_3^2-\sum_i t_i-a.$$
The general squareclass proof makes this rational residual represented. When $g_3=0$, the polynomial has degree five, and its five prescribed roots already account for every root.

## Verified domains

The five-label catalogue contains 3,769 charts. Signed quadratic and cubic Hermite interpolation on the 4 marks and 5 branch points, with nonbranch contacts of the needed multiplicities, tested 2,558,188 interpolants. The initial step found 527 additional rational nonbranch abscissas. Subsequent rational point insertions and residual reductions produced a set of 545 additional points on 371 curves that stabilized under the tested Hermite operations. Their score histogram is 541 with zero square linear factors and four with one. The independent verifier recomputes every quintic value and all five square tests. All 14 represented branch rows in the whole catalogue were already marked.

All 30,096 sign patterns on the four original distinct marks were tested, counting simultaneous sign reversal once and handling zero ordinates. None satisfied quadratic interpolation. Including rational class-compatible Hermite inputs produced 1,521 exact quintic factorizations. All residuals were among the four marks of the relevant chart. Exactly one residual coincided with an input of its particular interpolation. An independent solver reconstructs a quadratic from three confluent linear equations, verifies its full polynomial identity, all signed values and all 7,605 coordinate-class products.

For five- and six-point divisors on the base marked curves, the search checked 12,271,216 signed cases with at most two distinct branch points. There was one residual rational abscissa on chart 3670, a double root. On the enriched 371 curves, a separate full-row sieve checked 6,023,936 five- and six-point divisors. A full-row sieve on the base catalogue at lengths seven and eight checked 37,282,192 divisors. No new full row was found. Exceptional reduction primes are deferred whenever a leading coefficient could make the divisor degree drop. A manufactured genus-two example with seven prescribed rational abscissas recovers both planted points 36 and 49 from a five-point divisor and the single point 49 from a six-point divisor.

The unrestricted missing-column quartic was solved on all 33,710 distinct oriented four-by-fours extracted from the catalogue. It gave 62 rational roots on 32 cores. Two candidates satisfied the four individual square conditions; in both, the column and row duplicated existing labels. All 134,732 available cubic tangencies on these oriented cores were also tested; no rational candidate survived the degree-eight eliminant. Additional common-anchor graphs and independent two-by-two primitive-anchor campaigns are detailed in their receipts. These are finite collections of starting rectangles. The unrestricted height conclusion applies to the specified polynomial completion condition on each examined core.

The collective graphs supplied 1,947 additional unoriented four-by-fours and 1,428 more after the four conic moves. Their 6,750 orientations yielded 48 rational prospective columns and no four-square column. Independently, primitive two-by-two seeds with largest integer root 1–100 and 101–180, each with all extra root denominators through 180, gave 10,376 and 24,350 distinct unoriented four-by-four cores, respectively. The two resulting quartic runs tested 20,752 and 48,700 orientations. Their totals are reported separately because their affine classes can overlap. Each rational parameter and its original defining polynomial is recorded.

## Replay

The earlier marked catalogue, the two preceding rectangle lists, and the two previously published helper directories supply the geometry. The complete genus-two point and polynomial-record packet is `five-factor-records.tar.gz`. The four separate compressed four-by-four lists use normalized rational row and column labels. The first independent check below only needs Python for the recorded parameter cases. The general root finder uses SymPy for exact factorization when a small prime does not rule out a rational root.

```sh
export PYTHONPATH="$PWD/../../rational-fifth-row"
tar -xzf collective-gap-records.tar.gz
tar -xzf five-factor-records.tar.gz
python verify_genus_evidence.py --directory . --out verification.json --quartics quartic-3769.json quartic-collective.json quartic-collective-conics.json primitive-quartic-100.json primitive-quartic-180.json tangent-3769.json
g++ -O3 -std=c++17 genus_two_sieve.cpp -o hermite -lgmpxx -lgmp
python genus_two_controls.py --binary ./hermite --out hermite-controls.json
g++ -O3 -std=c++17 mumford_sieve.cpp -o mumford -lgmpxx -lgmp
python mumford_controls.py --binary ./mumford --out reduction-controls.json
python complete_four_by_four.py --census marked-census.jsonl.gz --previous higher-generator-seeds.json high-mixed-new.seeds.json higher-cycle-frontier.seeds.json collective-extended.seeds.json collective-conics.seeds.json --out catalogue-quartics
```

The finite computations and the sufficient conditions leave the unrestricted original existence problem open.

Across the graph-only four-by-fours and both primitive height bands, after dropping orientations already present in the base catalogue, 64,802 distinct orientations remained. Their 259,164 available cubic tangencies had no rational root. With the base catalogue the tangent result covers 393,896 conditions on 98,512 different oriented cores. The independent audit used a second resultant expression for all 142 reported rational parameter occurrences in the quartic campaigns and verified every residual row it produced.
