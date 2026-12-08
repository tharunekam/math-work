# Full-row classes in the Jacobians of 3,769 marked rectangles

Fix five distinct rational column labels \(c_j\) and the smooth genus-two curve \(C:y^2=f(x)=\prod_j(x+c_j)\). Its point at infinity defines the embedding into its Jacobian \(J\). A **full row** is a rational parameter \(t\) for which all five \(t+c_j\) are rational squares, including zero. Each input rectangle supplies four distinct full rows. The computations below determine a specified subgroup of \(J(\mathbb Q)\). They give rank lower bounds and a finite search for new full rows.

## The generators and the squareclass map

For one marked row \(r\), choose the nonnegative rational roots \(s_j=\sqrt{r+c_j}\). Split
\[
   \prod_j(s_j+T)=E(T^2)+T O(T^2),\qquad U(X)=O(r-X),\quad V(X)=E(r-X).
\]
The elementary norm identity is \(f(X)-V(X)^2=(X-r)U(X)^2\), with \(U\) monic quadratic. Its Mumford representative \((U,V\bmod U)\) defines a rational class \(H\) satisfying \(2H=-P\) for the marked point \(P=(r,\prod s_j)\). A repeated root of \(U\) is counted with multiplicity in this identity. At a branch point \(b_j=-c_j\), one has \(U(b_j)=\prod_{h\ne j}(s_h+s_j)>0\), directly by substituting \(T=s_j\), or by taking the constant term of the odd part when \(s_j=0\). Thus these effective half-divisors contain no branch point. The rational two-torsion group \(J[2]\) consists of the identity, the five branch classes \(W_j=(b_j,0)\), and their ten pairwise sums. All choices of half differ by this group.

Use the odd-degree two-descent homomorphism \(\delta:J(\mathbb Q)/2J(\mathbb Q)\hookrightarrow(\mathbb Q^\times/\mathbb Q^{\times2})^5\). On a nonbranch point its entries are the classes of \(x+c_j\). For \(W_j\), replace the vanishing coordinate by \(f'(b_j)\). For the chosen half-divisor, the five entries are the positive values \(U(b_j)\) above. Every rational point specifying a full row has trivial image, and conversely a trivial point image gives a full row, including at a branch. The half formula and the two-descent map are established constructions. [Zarhin, Division by 2 on hyperelliptic curves and Jacobians](https://arxiv.org/abs/1606.05252). [Schaefer, 2-descent on the Jacobians of hyperelliptic curves](https://doi.org/10.1006/jnth.1995.1044).

Write \(H_i,P_i\) for the four halves and marks. For each curve evaluate \(\delta(\sum a_iH_i+T)\) at the 16 parity vectors \(a\in\{0,1\}^4\) and the 16 elements \(T\in J[2]\). The positive-root formula gives each half coordinate directly. A second implementation computes it from the odd polynomial, certifies every retained product is an exact rational square, and uses signs, valuation parities and quadratic characters of local units to prove that the displayed kernel contains every allowable coset. All required finite characters used odd primes at most 13.

Across the 964,864 possibilities on the 3,769 charts, no nonzero half parity survives. On 3,755 charts the only surviving torsion element is zero. On the other fourteen, it is either zero or the already marked branch point. Consequently
\[
  \big\langle H_1,H_2,H_3,H_4,J[2]\big\rangle\cap 2J(\mathbb Q)
       = \langle P_1,P_2,P_3,P_4\rangle
\]
on every chart. The left-hand subgroup contains all rational half-divisors of all four marked points. Each surviving even-coefficient sum of halves is a sum of original marks, and the converse follows from \(2H_i=-P_i\). There is no height cutoff in this conclusion.

## Auxiliary rational points and the known subgroup

The earlier quintic search supplied 545 additional rational nonbranch points on 371 curves. Each was chosen with nonnegative ordinate. An additional 386,048 parity combinations yielded 1,396 admissible cosets. The independent local character calculation checked 1,350,912 cosets in total and found all 5,179 kernel elements across the base and enriched computations.

Exact rational Jacobian addition expresses 528 auxiliary points using only the four \(H_i\) and rational two-torsion on their own curve. The remaining seventeen points occur on four charts. On each of those take the following auxiliary point \(Q\), choosing the positive ordinate. Every one of the seventeen, including each of the four choices, has a checked expression \(\pm Q+\sum n_iH_i+T\) on its own curve.

| Zero-based chart | \(x(Q)\) |
|---:|---:|
| 597 | \(23,991,296\) |
| 823 | \(47,154,865,235,904\) |
| 1,256 | \(138,308,544/25\) |
| 1,578 | \(-1,152,288,993,856\) |

An independent divisor calculation constructs an explicit principal function for each of the 545 reported equalities. Replace each negative point divisor by its hyperelliptic conjugate, giving an effective finite zero divisor of degree \(N\) and target pole \(N\infty\). At a conjugate pair of nonbranch abscissas, compute the selected ordinate over the rational quadratic residue field. For a repeated closed point, lift its ordinate successively modulo powers of the irreducible abscissa polynomial, using \(y^2=f\). A simple branch point requires the corresponding function value to vanish. Exact integer linear algebra constructs \(A(x)+B(x)y\) with the prescribed zeros and checks both the local polynomial remainders and
\[
     \max(2\deg A,5+2\deg B)=N .
\]
The pole order equals the sum of all prescribed zero multiplicities, so the resulting function certifies the class equality directly. The compressed record supplies every numerator polynomial and every coefficient of \(B\).

Let \(S\) be the subgroup generated by the original sixteen torsion elements, all marked halves and all 545 available auxiliary points on their respective curves. On 3,765 charts, \(S\cap2J(\mathbb Q)=\langle P_1,P_2,P_3,P_4\rangle\). On the four charts in the table it is exactly \(\langle P_1,P_2,P_3,P_4,2Q\rangle\). Indeed, the five squareclasses of the chosen \(Q\) give an independent vector modulo the images of the marked halves and torsion. Hence a class in the enlarged group with trivial descent image has an even coefficient on \(Q\), and the base calculation applies to the remaining terms. This determines the full-row candidates inside \(S\) at every height.

The same computation gives rank bounds without assuming generators of the whole Jacobian. By the Mordell–Weil theorem and rationality of all 16 points of \(J[2]\), the dimension of \(J(\mathbb Q)/2J(\mathbb Q)\) is \(\mathrm{rank}\,J(\mathbb Q)+4\). The base images span eight dimensions on 3,755 charts and seven on the fourteen branch charts. The four curves in the table acquire a ninth dimension. On 3,751 charts the resulting lower bound is four, on 14 it is three, and on four it is five. In each case the displayed number of nontorsion generators themselves are independent modulo torsion: the subgroup they and all rational two-torsion generate has at least this free rank by the same image-dimension argument and at most this rank by its generator count. A marked branch point and its half are torsion.

## Search for the twenty-fifth square

On the four rank-five curves, the bound \(|n_1|,\ldots,|n_4|\le63\), \(1\le n_5\le63\) gave exactly 65,556,449,532 distinct vectors \(\sum_{i=1}^4 n_iP_i+2n_5Q\). Negating a divisor preserves its abscissas. The inner box through 32 used 17 good primes, and the disjoint outer shell used 24. No vector could be a full rational point or a rational sum of two full points. At each good prime the checker constructs the generated subgroup using Cantor addition, enumerates all five-square points on the reduced curve together with infinity, and forms all sums of two such points. A rational full row specializes to the enumerated local set, including infinity if its denominator has positive valuation. A positive control replaced \(Q\) by a known mark, so an independent symbolic calculation predicted reductions to one or two full points. All 464 required returns, counting the control runs, were recovered.

The separate short signed search used every allowable auxiliary-point parity on the 371 enriched charts, all signs up to simultaneous reversal, and translations by the original four marks with coefficients in \(\{-1,0,1\}\). It tested 1,049,922 combinations and evaluated all 237,454 local survivors exactly over the rationals. It recovered the four previously marked rows on each of the 371 curves, totaling 1,484 marked row occurrences. No new full row appeared. A quadratic reduced divisor containing one rational full row and having trivial descent image automatically splits over the rationals and has a second full row, using the multiplicative descent rule. This justifies screening both singletons and pairs.

The rank bounds are lower bounds. The subgroup calculations leave rational divisor classes outside the generated subgroups and unrestricted coefficient heights available. No 25-cell witness was found in these searches.

## Replay

Extract the compressed records and the predecessor archives following `PadeCompletion.md`; the original geometry comes from `marked-census.jsonl.gz` followed by the five chart files in `half-classes.json`. The extra point list is `genus-two-closed.json` in the five-factor archive. Python 3.12, SymPy, GMP and C++17 suffice.

```sh
export PYTHONPATH="$PWD/../../rational-fifth-row"
tar -xf jacobian-subgroup-records.tar.xz
g++ -O3 -std=c++17 half_jacobian.cpp -lgmpxx -lgmp -o half-jacobian
g++ -O3 -std=c++17 rank_five.cpp -lgmpxx -lgmp -o rank-five
python half_class_audit.py --base half-classes.json --extra half-enriched.json --out audit.json
python half_relation_audit.py --base half-classes.json --ordinary half-membership.json --higher rank-five-membership.json --rank rank-five-32.json --out principal
python rank_five_controls.py --base half-classes.json --rank rank-five-32.json --binary ./rank-five --out controls.json
python rank_five.py --base half-classes.json --extra half-enriched.json --binary ./rank-five --radius 63 --inner 32 --primes 24 --out outer.json
```
