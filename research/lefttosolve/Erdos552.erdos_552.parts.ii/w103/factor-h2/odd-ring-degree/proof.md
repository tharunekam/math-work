# Odd-order commutative-ring matching lifts

For a finite commutative nonfield ring of odd cardinality `q`, the minimum class degree `k` of a full multiplication-table lift with at most one common outgoing neighbor satisfies

`k ≤ floor(q/3) + 5`.

The constant 5 is attained at `q = 49`. For every odd order except 25, 35 and 49, the stronger bound is `k ≤ floor(q/3) + 3`. The respective exceptional upper bounds are 12, 15 and 21. If the class relation is symmetric and loopless, the order-49 upper bound improves to 20, so the uniform additive constant for that subclass is at most 4.

This note gives a mathematical proof and executable finite checks. The preceding Lean run accepted the ring colorings and rectangle implication; the new incidence inequality and the sharpness construction below have a written proof and independently replayed finite data. [Preceding source and native check](https://github.com/tharunekam/math-work/actions/runs/47549233995)

## Graph model and ring colorings

Label the `q` classes by an arbitrary map `L` to the ring `R`. The class relation `E(i,u)` may be directed. Each allowed class pair carries the matching specified by

`(i,x) → (u,z)  iff  E(i,u) and x+z=L(i)L(u)`.

The hypothesis bounds the number of common outgoing neighbors of two distinct lifted vertices by one. Each class row has at least `k` allowed columns. These are precisely the conditions of `Ramsey552.UniversalRingBound.Feasible`. The one-element ring has class degree at most one. We now take a nonzero nonunit `a` in a nontrivial nonfield ring.

Use an additive quotient color modulo `aR` and a multiplication color `x ↦ ax`. Put `r,s` for their numbers of colors. Both are at least two, since the nonzero proper ideal `aR` has at least two elements and at least two cosets. Also `rs=q`. Equal quotient colors of two row labels make their difference a multiple of `a`. Equal multiplication colors of two column labels make their difference annihilated by `a`. The product of these differences is zero. Commutativity gives the same implication if the two colors are exchanged. Thus choose the orientation with `r ≥ s`, using `r` row colors and `s` column colors. An arbitrary labeling can omit colors or repeat labels.

Take distinct same-color rows `i,j`. Consider two distinct column indices `u,v` that are common class neighbors with the same column color. The identity

`(L(j)−L(i))L(u) = (L(j)−L(i))L(v)`

gives the same two lifted targets to rows `(i,0)` and `(j,(L(j)−L(i))L(u))`. Their target fiber coordinates are `L(i)L(u)` and `L(i)L(v)` respectively. Distinct class indices ensure both lifted source vertices and both lifted target vertices are distinct within the respective pairs. This contradicts the common-neighbor condition. It follows that two rows of one row color share at most `s` column indices.

The pinned sources are `PrincipalColors.lean`, `UniversalRingBound.lean` and `RingCoreNative.lean` in the 29-module packet. [Source tree at the verified commit](https://github.com/tharunekam/math-work/tree/0c746ddae258748be52eab0268ac2b5bf1dccac1/research/math-fleet/workers/w103-ring-sharp)

## Two incidence bounds

At least `s` rows have one color, by `q=rs`. Select exactly `s` such rows. Keep exactly `k` columns in each row, and let `d_u` count the kept entries in column `u`. Then `Σ d_u = sk`. Double-counting ordered pairs of distinct rows in columns gives

`Σ d_u(d_u−1) ≤ s²(s−1)`.

Cauchy–Schwarz applied to the `q` column totals yields

`s²k² ≤ q Σ d_u² ≤ q (sk+s²(s−1))`,

and hence

**`k² ≤ rk + q(s−1)`.**

The union of the selected sets of columns has size at least the sum of their sizes minus the sum of their pairwise intersection sizes. Consequently

`q ≥ sk − s·binom(s,2)`, so **`k ≤ r + binom(s,2)`.**

The first estimate uses the classical common-neighbor counting method for Zarankiewicz problems. The ring-dependent step is the choice of the two colorings and the orientation that makes the pairwise intersection bound `s`. [T. Kővári, V. T. Sós and P. Turán, *On a problem of K. Zarankiewicz*, Colloquium Mathematicum 3 (1954), 50–57](https://doi.org/10.4064/cm-3-1-50-57)

## Uniform odd orders

The factors `r,s` are odd. If `s=3`, the union bound directly gives `k ≤ q/3+3`. Suppose `s≥5` and `r≥13`. If `k ≥ floor(q/3)+4`, then `3k ≥ q+10`, including both nonzero residues of `q` modulo three. Thus

`3(k−r) ≥ (s−3)r+10 = 9(s−1)+(s−3)(r−9)−8 ≥ 9(s−1)`.

Because `3k>q`, this implies `k(k−r)>q(s−1)`, contradicting the first incidence bound. All remaining factors occur in the table. Its quadratic column is the largest integer satisfying the first bound.

| r | s | q | Quadratic | Union | Smaller bound |
|---:|---:|---:|---:|---:|---:|
| 3 | 3 | 9 | 6 | 6 | 6 |
| 5 | 3 | 15 | 8 | 8 | 8 |
| 5 | 5 | 25 | 12 | 15 | 12 |
| 7 | 3 | 21 | 10 | 10 | 10 |
| 7 | 5 | 35 | 15 | 17 | 15 |
| 7 | 7 | 49 | 21 | 28 | 21 |
| 9 | 3 | 27 | 13 | 12 | 12 |
| 9 | 5 | 45 | 18 | 19 | 18 |
| 9 | 7 | 63 | 24 | 30 | 24 |
| 9 | 9 | 81 | 30 | 45 | 30 |
| 11 | 3 | 33 | 15 | 14 | 14 |
| 11 | 5 | 55 | 21 | 21 | 21 |
| 11 | 7 | 77 | 27 | 32 | 27 |
| 11 | 9 | 99 | 34 | 47 | 34 |
| 11 | 11 | 121 | 40 | 66 | 40 |

At `q=25,35,49` the bounds differ from `floor(q/3)` by 4, 4 and 5. All other entries satisfy the additive-3 bound.

## A prime-square equality construction

At order `q=p²`, where `p` is prime, the nontrivial factors must both equal `p`. The degree bound becomes

`k ≤ floor(p(1+sqrt(4p−3))/2)`.

Take `R=F_p×F_p`, and label the classes by the elements of the ring. Let `D⊂F_p` have no repeated ordered nonzero difference. From `A=(i,j)` to `B=(u,v)`, use the class relation

`i+j+u+v ∈ D`.

Each class has degree `p|D|`, since fixing `u` and one element of `D` determines `v`. The class relation is symmetric. To establish the common-neighbor condition, assume two distinct lifted sources share two distinct lifted targets. Two different source vertices in the same class cannot have a common target, since the fiber map is a matching. The two target classes also differ, since one source has at most one neighbor in each target class. Eliminating the four fiber coordinates shows

`(A−A′)(B−B′)=0`

in the product ring. Thus the two row labels differ in just one coordinate and the column labels differ in just the other. The two row sums differ by some nonzero value `d`; the two column sums also differ. The four allowed class arcs would realize the same `d` as an ordered difference of elements of `D` in two different ways, a contradiction. The same reasoning applies to the directed relation `i+j−u−v ∈ D`.

If every nonzero residue occurs as an ordered difference, then `|D|(|D|−1)=p−1` and `k=p|D|` attains the quadratic upper bound. The following small perfect difference sets give exact degrees.

| p | D | q | Exact k |
|---:|---|---:|---:|
| 3 | 0, 1 | 9 | 6 |
| 7 | 0, 1, 3 | 49 | 21 |
| 13 | 0, 1, 3, 9 | 169 | 52 |
| 31 | 0, 1, 3, 8, 12, 18 | 961 | 186 |

The difference sets are classical incidence constructions. The calculations here apply them to the stated ring lift. [J. Singer, *A theorem in finite projective geometry and some applications to number theory*, Transactions of the AMS 43 (1938), 377–385](https://doi.org/10.1090/S0002-9947-1938-1501951-4)

For `p=7`, the symmetric presentation has 21 diagonal class arcs. A second presentation uses the directed difference rule with the translate `D={1,2,4}`, which excludes zero and makes every arc irreflexive. The degree 21 is sharp for the published feasibility predicate. The following parity argument clarifies the loopless symmetric case.

Assume `q=49` and `k=21`. Here `r=s=7`. A row color class of size `h>7` would yield, by the same count on all its rows trimmed to degree 21,

`21² ≤ 49·7 + (49/h)(21−7) < 441`.

Every color class therefore contains exactly seven rows. Within any such class let `e` be the total of its original outgoing row degrees, before trimming. Cauchy–Schwarz and the pair bound give `e² ≤ 49(e+294)`. Equality holds at `e=147` and the left side minus the right side is strictly increasing for `e≥147`. All seven row degrees, each at least 21, must equal 21. A symmetric loopless relation on 49 classes has even degree sum, whereas `49·21` is odd. This proves the stated upper bound 20 for that subclass.

## Reproduction

Run `node verify.js`. The script exhausts all 15 small factor pairs and their integer bounds, checks the four displayed difference sets, and constructs both order-49 lifts explicitly. For each lift it verifies 50,421 directed incidences on 2,401 lifted vertices. It tests every shared-neighbor incidence of a distinct pair of source vertices, 504,210 in each graph, and independently checks the fiber-difference constraint for each of 1,176 distinct class pairs. The committed JSON is the output of the same JavaScript checks.

This result concerns the family of multiplication-table lifts. The registered Erdős 552 Ramsey statement still requires arguments outside this construction family.
