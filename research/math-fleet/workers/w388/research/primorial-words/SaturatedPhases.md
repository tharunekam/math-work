# Most allowed offset sets in a fixed primorial phase

Let P(v) be the product of primes through v. Let Y(u) be the largest length of an interval coverable by one residue class per prime through u. Choose an actual cover of [1,H] through u, take D=⌊H/2⌋, and fix the rows through w<u. The Chinese remainder theorem gives one integer c modulo Q=P(w) such that the surviving physical sites t satisfy gcd(c+t,Q)=1. Write U for these sites in [1,H]. Among anchor locations a∈U∩[1,H−D], set r=c+a modulo Q and E_r={d∈[1,D]:gcd(r+d,Q)=1}. Thus a+d is inside the original covered interval for every d∈E_r. Each anchor has its own offset set, with M_r=|E_r|.

For each anchor a let F_a be the fraction of its k-subsets S⊂E_r that occur as the complete next k positive offsets in the ordinary increasing list of reduced residues through x, at a first unit congruent to r modulo Q. The occurrence location may vary with S. The counting upper bound F_a≤1 is exact. The estimates below give F_a=1−o(1) simultaneously for a 1−o(1) proportion of the original prefix-surviving anchors. In these applications Q>H, so the selected anchors also give distinct first-unit phases.

## The finite repair calculation

Let R be the number of fresh primes in (u,x]. For t∈U give it the nonnegative cost
$$
     C(t)=\sum_{w<p\le u,\ t\in A_p}|U\cap A_p|,
$$
where A_p is the old covered class in the full interval. Retain the prefix rows. Remove every later old row containing a requested mark, then choose a new residue avoiding all the marks. A row is large enough if w>k+1. Every newly exposed unmarked site lies in U and its old witnessing row met a mark. Thus at most C(a)+Σ_{d∈S}C(a+d) sites require repair, even when a site had multiple old witnesses. For each such site e a fresh row through e is forbidden only if its prime divides a nonzero e−t for a mark t. If H≤x² and u≥αx with fixed α>0, at most two sufficiently large such primes divide any one difference. With k=o(R), every cost sum ≤R/2 admits the greedy choice of distinct repair primes. Assign every remaining prime a class missing all the marks.

The resulting pattern has a first unit in the required phase and exactly the requested marked offsets on the arm. It occurs inside an ordinary primorial period. There are ≥R/3 unused primes once x is large, each allowing at least p−k−1 distinct classes. Varying those classes gives more than H translations modulo P(x), while at most H translations of the ordered interval cross the end of an ordinary period.

For a population of M offsets of costs c_d, the arithmetic mean of the k-subset cost sums is k(Σc_d)/M. Each labeled site belongs to exactly binom(M−1,k−1) subsets. If the average anchor cost and the mean cost in every eligible arm are at most μ with kμ=o(R), Markov gives exceptional anchor proportion at most 4μ/R and uniformly F_a≥1−4kμ/R for the other anchors. This is a statement about the conditional fraction after fixing the anchor. No independent inclusion of the k marks is used. The companion native check tracks carefully the Lean source WordRepairBudget.lean for the binomial count, its weighted sum, and the integer Markov bound for the complete list of subset selections.

## Two ranges of the original height

In the subquadratic range of GrowingRank.md, take k=⌊x^κ⌋ with 0<κ<1/2, 0<ε<1−2κ, H≤x^(2−2κ−ε), H≫x, and w=(H/x)(k+1)(log x)^(B+6). The same one-dimensional lower sieve gives ≫H/log w candidates on every length-D arm and among the anchors. The full energy is at most Σ_{w<p≤u}(H/p+1)²≪H²/w+H loglog x+x. Dividing by the minimum arm size bounds each arm's average by μ≪(H/w+loglog x+x/H)log w. This proves kμ=o(R) even with fresh stock of order x/log^(B+1)x. It applies to any exhibited old cover in the specified range, including the truncation of an extremal cover.

There is also a full-height application of François Brunel's earlier stock and exposure estimates. Fix 0<α<1, take u=⌊αx⌋, and let H=Y(u), so H≫x and H≪x²/(log x)². Use z=√D log D/4 as prefix cutoff. His translated-window lower bound gives ≫H loglog x/(log x)² survivors in every arm and in the anchor interval. The unsimplified per-window mean charge estimate with T=D≍H is
$$
 O\left(\frac{\sqrt H}{(\log x)^2\log\log x}+H^{1/4}(\log x)^{O(1)}\right).
$$
The tail is absorbed for H≫x. All charges count the entire global set U in the removed row. Equivalently apply his global energy sum with a constant-factor window at this cutoff, then divide by each uniform stock lower bound. If z≥u, the uniform positive stock at z, after extending the old assignment, would contradict the original full cover. The same donor argument allows 1≤k≤c x log x/√H with fixed c small enough that k+1<z for large x. Then kμ/R=O(1/loglog x). The original result fixes a single rich set and allows every small subset from it. The mean-cost calculation here measures the unconditional fraction among the entire eligible population at each retained phase. This application uses the published preprint estimates as analytic inputs.

## Relative cardinality on polylogarithmic prefixes

Take k=⌊(log x)^ν⌋ for fixed ν>0, H≤x(log x)^A with fixed A, H≫x, and the preceding elementary w, which is bounded by a fixed power of log x. The length-D interval has, uniformly in all phases r,
$$
     M_r=D\prod_{p\le w}(1-1/p)(1+O_T((\log x)^{-T}))
$$
for every fixed T. To see this, apply both parities of the elementary Bonferroni inequalities to a truncation order within two of (log x)^(1/3). On the density side the tail is bounded by Σ_{j>m}(Σ1/p)^j/j!, smaller than every fixed negative power of log x. Counting each CRT class over the interval incurs an absolute rounding error of one. The total rounding error is at most (2+π(w))^(m+1)=exp(o(log x)). Mertens's product is of order 1/log w. Hence the relative error in M_r is o(1/k), and k²/M_r=o(1). For all but o(1) of the eligible anchors the number of allowed k-sets physically realized at that phase is therefore
$$
     (1+o(1))\frac{(D\prod_{p\le w}(1-1/p))^k}{k!}.
$$
This assertion compares counts within the arc length D. It gives a local gap-pattern statistic while leaving the registered explicit order of Y open.

## Finite reproduction

The input is the certified cover on sites 1…189 following 7749922993964328243187816621 in the 73-primorial wheel. The program independently verifies an old divisor at every site and runs 36 choices of early cutoff, fresh cutoff and offset count. It enumerates all k-subsets at each eligible anchor, checks the exact binomial mass by direct summation, and explicitly constructs and sitewise replays one ordinary CRT witness for each parameter choice with a certified set. The bounds for the remaining subsets follow by the finite greedy repair above: differences have absolute value <189 and cannot have two prime divisors >73. Two spare primes offer more than 189 valid CRT translations.

At early cutoff 19 and final cutoff 149, all 887 eligible two-offset choices at 13 anchors and 2,464 of the 3,048 three-offset choices satisfy the conservative greedy budget. Raising the final cutoff to 223 certifies all 7,161 eligible four-offset choices in these phases. At early cutoff 13 and cutoff 223 it certifies all 25,866 four-offset choices at 16 anchors. Counts sum labeled phase/offset instances; different phases can realize the same gap word.

Source provenance: [Brunel, uniform window selection, full exposure, and rich sets](https://github.com/francoisbrunel/open-math-agents/blob/12a9f5d8f7fd3a39b7e3fafe4c5c168491243bb2/research/erdos687/couverture_par_echelles_687.tex#L9370-L9526). The companion GrowingRank.md records the previous gap literature and the polynomial-rank upper bound. No priority claim is made.
