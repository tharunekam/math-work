# Divisible differences of private sites in a maximal prime cover

Let one chosen residue at each prime through x cover every integer of an interval I of H consecutive integers, with H≥9. Write Y(x) for the largest possible such H. The **owners** of n∈I are the primes whose chosen classes contain n. A site is private if it has just one owner. Choose any set R of N odd primes through x, each at least Q>√H, each owning exactly one globally private site u_q. Write U for the set of these N distinct sites. The theorem allows every other prime row, including the original row for 2, to remain fixed.

For each q∈R and each unordered pair of distinct anchors u_r,u_s congruent modulo q, count one event. Necessarily q,r,s are distinct by privacy, and at most one prime of R divides any nonzero difference of two sites in I. The event count T is therefore the number of unordered pairs of anchors whose difference has a divisor in R. Put L=max(1,max_{q in R,a mod q} |U∩(a mod q)|). For j=2,3 let E_j count sites whose full set of owners has cardinality j and lies in R. Let S count all sites whose owners lie in R and have cardinality at least two.

**Theorem.** If H=Y(x), then
```
T ≤ (2L−1) E₂ + 2 E₃.
```
For any H as above, writing δ=Y(x)−H, one has
```
T ≤ (2L−1) E₂ + 2 E₃ + (3/2) N(L+1)(δ+√(2δS)).
```

## The three-row reassignment

For an event with q as the common divisor of u_r and u_s, consider removing q,r,s. Their private sites are exactly u_q,u_r,u_s. If every other original site retains an owner, place q on the common class of u_r,u_s, place r on u_q, and leave s free. Label such an event clean. A nonclean event must have a site whose entire owner set is a pair or triple from {q,r,s}.

One particular pair-owned site, say with owners r,s, can spoil at most one event with the third prime as divisor, since |u_r−u_s|<H<q₁q₂ for any two distinct candidate divisors. When r is the divisor, the anchor u_s has at most L−1 partners in its class. The same argument with r,s reversed bounds the total by 2L−1.

A site n with owners q,r,s can spoil at most two of the three orientations of that triple. For example, if r and s are both possible divisors, then r divides both u_r−n and u_s−u_q, and s divides both u_s−n and u_r−u_q. All four sites avoid the fixed class of 2, so 2rs divides u_r+u_s−u_q−n. Its absolute value is less than 2H<2rs, giving u_r+u_s=u_q+n. A third possible orientation, using q and s in place of r and s, would also give u_q+u_s=u_r+n. This contradicts u_q≠u_r. Summing over the sites bounds the nonclean event count by W=(2L−1)E₂+2E₃. A clean event frees one row to cover an immediately adjacent exterior site, proving the first inequality.

## Simultaneous repairs and stability

For a given q there are at most N(L−1)/2 events having divisor q, by summing the unordered pairs in its residue classes. At most N−1 events have u_q as one of the two anchors, since its difference from each other anchor has at most one R divisor. Every label therefore belongs to at most A=N(L+1)/2 events. Greedily retain vertex-disjoint clean triples until none remain. If t triples are retained, every clean event meets at least one, so T−W≤3At.

Removing a union of triples can uncover sites that survived every single triple removal. For each site with ≥2 owners all belonging to the union, its owner set meets at least two different triples by cleanliness. Choose any two such triples and add one edge between them. The resulting simple graph has at most S edges. For an independent set of triples, no site outside their private anchors loses all owners. Apply the three-row reassignment within every selected triple. The free rows can cover as many consecutive exterior sites as the number of selected triples. If t>0, the graph has an independent set of size at least t²/(t+2S): a uniformly random order retains each vertex preceding its neighbors with probability 1/(deg+1), and Cauchy–Schwarz gives the stated bound. Thus t²≤δ(t+2S) and t≤δ+√(2δS). For t=0 there are no clean events. Substitution proves the second inequality.

A second extraction gives a subset of R of size at least N²/(N+2T+2S) when N>0. Join the two anchor labels for each divisible pair, and join two owner labels at each site counted by S. Any independent subset leaves exactly its private anchors exposed upon removal. No prime anywhere in R divides a difference of two retained anchors.

## An analytic upper bound at an actual maximum

The prime rows up to √H outside R give one forbidden residue modulo every such prime for U and all the sites counted by S. On an interval of J integer positions with one excluded residue at every prime up to √J, the uniform large-sieve estimate is O(J/log(2+J)). In Montgomery and Vaughan's *The large sieve*, Mathematika 20 (1973), Corollary 1 (equations 1.7–1.8), use z=√J; the denominator exceeds a constant times log(2+J) by summing μ²(d)/d for d≤√J. The numerator is O(J). Bounded J is covered by a change of the absolute constant. [Primary paper](https://doi.org/10.1112/S0025579300004708).

In particular S≪H/log(2+H). In each class a modulo q∈R, write n=a+qj. The possible j form an interval of length at most 1+H/Q. The small-prime exclusions transfer to j because q is invertible at every prime ≤√J. Since R is nonempty only when x≥Q, all the needed prime rows are present. Thus L≪(1+H/Q)/log(2+H/Q). At a global maximum this gives
```
T ≪ [H/log(2+H)] · [(1+H/Q)/log(2+H/Q)].
```
For fixed A,B,c>0, if H≤x(log x)^A, Q≥cx and N≥x/(log x)^B, then T=o(N²). This restricts the differences of the private sites in any maximizing cover satisfying those three inequalities. No claim on how often such a cover occurs is required.

## Exact examples

`verify.py` independently checks the assignments in `repairs.json` against the complete original vectors from [math-work #483](https://github.com/tharunekam/math-work/pull/483). Every tested integer and every retained prime class enters the final verification.

| Original gap width | R labels | L | Divisible pairs | Nonclean events | Pair-owned sites | Independent repairs | Resulting covered length |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 818538 | 1409 | 2 | 160 | 0 | 27 | 13 | 818789 |
| 820634 | 1408 | 2 | 114 | 1 | 20 | 13 | 820945 |
| 836706 | 171 | 1 | 0 | 0 | 3 | 0 | 836705 |
| 838310 | 202 | 1 | 0 | 0 | 7 | 0 | 838309 |

An original gap of width g has g−1 covered interior integers. The first two rows demonstrate simultaneous repairs on intermediate assignments. The last two rows give the stronger existing covered lengths at the respective cutoffs. In each row Q=⌊√(g−1)⌋+1 and E₃=0. The proof above is a written combinatorial argument. The large-sieve specialization uses the cited analytic estimate, and the companion computations are reproducible integer checks.
