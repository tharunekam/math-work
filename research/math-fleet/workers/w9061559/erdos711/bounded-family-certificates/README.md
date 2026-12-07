# Fifteen three-term progressions admit distinct representatives

**Theorem.** Let `P_i = {a_i, a_i+d_i, a_i+2d_i}` be at most fifteen three-term progressions in the integers. Suppose that the positive steps are pairwise distinct and each is coprime to six. There is a choice of one integer from each progression such that all the chosen integers are different.

**Application to Erdős 711.** Write `h_m(n)` for the least width such that every interval of that many consecutive integers contains distinct multiples of any specified set of at most `m` primes at most `n`. Then `h_15(n) ≤ 3n` for every positive integer `n`, and

```text
lim h_m(n)/n = 3     for every fixed 6 ≤ m ≤ 15.
n→∞
```

The upper bound is uniform in the initial point of the interval. Fifteen is the largest row count certified here. Whether the progression theorem holds for sixteen rows remains open in this computation. The number of prime rows in the original Erdős 711 problem grows with `n`.

## Incidence and the small cases

By Hall's theorem, a counterexample contains a minimal family of `t` progressions whose union has fewer than `t` sites. For `t ≥ 2` every `t−1` rows have at least `t−1` sites by minimality. Thus the union contains precisely `V = t−1` sites. A single nonempty row cannot fail.

Color each site by its residue modulo three. Each progression visits each color once. Two distinct rows cannot share two sites. The common distance would belong to both `{d_i,2d_i}` and `{d_j,2d_j}`; distinct odd positive steps exclude each possibility. The projections onto any two colors are therefore injective on rows. Let the three color sizes, in increasing order, be `A,B,C`. Then `A+B+C=V` and `AB≥t`.

For `V≤9`, we have `AB≤(V/3)²≤V`. At `V=10` the largest possible product is nine. These inequalities exclude all `t≤11`. At `t=12` the only sizes surviving the product test are `(3,4,4)`. Each of the three sites in the smallest class then pairs all four sites of the second class with all four of the third. The following lemma rules out even two such sites.

**Lemma.** Fix two distinct sites `a,a′` of one color. In the bipartite graph on the other two colors, the union of the matchings arising from `a` and `a′` has no alternating cycle.

An alternating cycle would give two perfect matchings on the same set `S` of sites, with at least two pairs. For a fixed site `a`, give each `x ∈ S` weight `w_a(x)=2` if it has opposite parity to `a`, and weight `−1` otherwise. For each matched pair `u,v` the odd-step progression has the identity

```text
w_a(u)(u−a) + w_a(v)(v−a) = 0.
```

Its two weights sum to four if `a` is the midpoint and to one if `a` is an endpoint. Summing determines `a` as a weighted average of `S`. The weights depend only on its parity, so `a′` must have opposite parity. Each matching uses at least one vertex of parity opposite to its fixed site per pair. Consequently `S` contains the same number of even and odd sites, and every pair has one of each. If `a` is even and `a′` is odd, the even and odd subsets `E,O` thus satisfy `O=(a+E)/2` and `E=(a′+O)/2`. These imply `diam(E)=diam(E)/4`, impossible for a set of at least two distinct even sites. This proves the lemma and the twelve-row case.

## Exhaustion of the remaining configurations

A site in the first class specifies a matching from the second class to the third. The three class sizes and the nonincreasing first-class degrees determine a small list of search shapes. The following are all their possibilities.

| Rows | Class sizes | Possible first-class degree partitions |
| --- | --- | --- |
| 13 | 4,4,4 | 4,4,4,1 · 4,4,3,2 · 4,3,3,3 |
| 14 | 3,5,5 | 5,5,4 |
| 14 | 4,4,5 | 4,4,4,2 · 4,4,3,3 |
| 15 | 3,5,6 | 5,5,5 |
| 15 | 4,4,6 | 4,4,4,3 |
| 15 | 4,5,5 | 5,5,4,1 · 5,5,3,2 · 5,4,4,2 · 5,4,3,3 · 4,4,4,3 |

The program `verify.mjs` generates these partitions from `A+B+C=t−1`, `A≤B≤C`, `AB≥t`, and the degree bounds. Label the first matching by its diagonal pairs `(j,j)`. Translate all sites by one if needed to make its first-class site even. The matched pairs can now be grouped by the three possible parity types. Unmatched labels may be sorted by parity within each class. First-class sites of equal degree may be ordered by parity and then by their list of matched pairs. These relabelings preserve every solution. The search enumerates every partial injection for each subsequent first-class site and forbids reuse of a second-to-third-class pair.

A three-term progression of odd step has one site of different parity from the other two. This site is its midpoint. For each possible row we thus obtain the exact linear equation `x_u+x_v−2x_mid=0`. As each matching is added, the verifier imposes its equations and rejects a branch as soon as either two different site coordinates are forced to coincide or two different steps are forced equal up to sign. It counts all configurations surviving these tests.

**Why the finite-field test proves the integer obstruction.** The computation uses the prime 1,000,003. Each midpoint equation has Euclidean row norm √6. A site-equality test adds a row of norm √2. Equality up to sign of two step vectors adds a row of norm at most √6 because the two progressions share at most one site. Every row sums to zero, so the rank of each tested matrix is at most `V−1`. Hadamard's determinant bound gives `6^((V−1)/2) < 1,000,003` for all the cases above. Reduction modulo the prime preserves the rank of the equation matrix and of every augmented matrix because every nonzero minor is smaller in absolute value than the modulus. A forced equality over the field is consequently a forced equality over the rationals. The code uses integer products below 2⁵³ throughout and checks the modulus by trial division.

| Rows | Degree patterns | Normalized parity masks over all patterns | Surviving configurations |
| --- | ---: | ---: | ---: |
| 13 | 3 | 270 | 0 |
| 14 | 3 | 444 | 0 |
| 15 | 7 | 1,344 | 0 |

Together with Hall's criterion and the smaller cases, this proves the theorem.

## A separate short integer certificate for thirteen rows

At thirteen rows the color sizes are `(4,4,4)`. There is a full matching in each color. A second full matching in the same color would give an alternating cycle, so its other degrees are exactly three. Identify the four pairs of the full matching. Each of the three remaining first-class sites now gives three directed arcs on four indices, with indegree and outdegree at most one. A directed cycle would make an alternating cycle against the full matching. Hence its arcs form a directed Hamilton path.

The independent checker `thirteen.mjs` enumerates these three paths, tests the cycle lemma in all three colors and checks the remaining incidence patterns under relabeling. Exactly 144 labeled patterns survive, all isomorphic to the one whose paths are `0123`, `1302`, and `2031` (successive digits form the arcs). It enumerates the six incidence automorphisms and all 108 admissible parity masks. Up to automorphism and reversal of all parities there are ten cases. In each case the file contains a short list of integer weights, each of absolute value one or two. Their weighted sum of midpoint equations is exactly a nonzero multiple of `x_i−x_j=0` for two distinct sites. The verifier checks all twelve coefficients of every identity independently. This check uses only small integers.

## Transfer to prime multiples and sharpness in the bounded range

In any window of `3n` slots every prime `p≤n` has at least three hits. If Hall failed for a family of at most fifteen primes, take a deficient subfamily. A prime at most three contributes at least `n` distinct sites by itself, already at least the number of primes in the subfamily. Thus all its primes exceed three. For each, choose three successive hits in the window. These progressions meet the theorem's hypotheses, giving a matching and contradicting deficiency.

For sharpness, fix `0<ε<1/3`. By the prime number theorem, `((1−ε)n,n]` contains order `n/log n` primes. Its unordered pairs have only order `n` possible differences. For all sufficiently large `n` some positive difference `g` consequently occurs at least five times. Pairs of difference `g` form a disjoint union of paths. Taking alternating edges in every path provides three pairwise disjoint prime pairs `(q_i,q_i+g)`, all in this interval.

Write `r=min q_i`. Prescribe the first positive offset of a multiple to be `r` for each `q_i` and `r−g` for each `q_i+g`. Both offsets lie in their respective intervals from one to the modulus. The Chinese remainder theorem chooses a common starting point realizing all six residues. The second hit of each paired row is the same site `r+q_i`. No row has its third hit before offset `3r`. In the window of `3r−1` slots, at most five sites thus serve six rows, and Hall fails. Hence `h_m(n) ≥ 3r > 3(1−ε)n` for each `m≥6`. The upper bound proves the stated limits for `6≤m≤15`.

Erdős described earlier additive-grid constructions for prime neighborhood unions in his 1978 paper, including work with Selfridge. The lower-bound construction here uses a rectangular two-by-three grid. [Erdős, 1978](https://www.renyi.hu/~p_erdos/1978-36.pdf)

## Reproduction and scope

From this directory run

```sh
node thirteen.mjs
node verify.mjs
```

Both exact source files were executed in ECMAScript V8. The small verifier returned 144 patterns, six automorphisms, 108 masks and ten verified integer identities. The general verifier returned the three zero-survivor rows above. These standalone mathematical certificates have no package dependencies. The canonical Lean reduction and Hall proof have separate receipts. This bounded-family argument currently has a paper proof with executable finite cases.
