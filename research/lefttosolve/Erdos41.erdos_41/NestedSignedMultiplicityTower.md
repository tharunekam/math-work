# A critical integer row exhausted by a nested sequence of optimal-power finite-ambiguity subrows

A single near-unique critical row A from [PerturbedB3Extraction.md](PerturbedB3Extraction.md) admits subsets

    B₁ ⊂ B₂ ⊂ ⋯ ⊂ A,                    ⋃_(g≥1) B_g=A,

such that for each fixed g, with α_g=g/(3g+2), both ordinary and uncancelled signed triple multiplicities of B_g are at most g everywhere and B_g(X)≍X^α_g. The lower and upper counting constants can be taken independent of g; the onset may depend on g. Each level satisfies the unique-row proportion estimates in [BoundedSignedMultiplicitySubrows.md](BoundedSignedMultiplicitySubrows.md). In particular B₁ has at least a fixed multiple of X^(1/5) sites at every sufficiently large cutoff.

For g≥2, let χ_g(X) be the minimum number of genuine B₃ classes needed to partition B_g∩[1,X]. Then

    χ_g(X) = X^(α_g−1/5+o(1)) = X^[(2g−2)/(5(3g+2))+o(1)].

Already B₂, a Sidon row whose ordinary and uncancelled signed fibres have at most two representations, cannot be partitioned into finitely many genuine B₃ sets. Its finite-prefix coloring exponent is 1/20.

## Coupled proposals and the cost of a higher-level mark at a lower level

Use the independent prehost, its deterministic site probabilities p_x, and the almost-sure Sidon subset A from the cited proof. Use independent uniform random variables U_x, independent also of the prehost. The unrestricted g-th proposal among A accepts site x when U_x≤u_g(x)=d(1+x)^(α_g−1/3), for one common small d≤1. Denote this proposal by S_g. The proposals are nested because α_g increases. In every sufficiently late occupied shell of scale Y=4096^j, S_g contains at least c₀dY^α_g sites almost surely, for each fixed g and an absolute c₀ for this construction. This is conditional Bernoulli concentration on the original lower shell count in A. The uniformity of c₀ uses 1/5≤α_g<1/3 so the probabilities are comparable uniformly throughout [2Y,4Y]. Likewise each S_g has an O(dY^α_g) upper bound eventually, with a uniform constant.

Let F_h consist of the first floor(h/8) sites of A. For every h mark the largest site of each (h+1)-member collection of distinct representatives with one common ordinary or signed label in S_h∪F_h. Write M_h for all resulting marked sites. No member of F_h is marked this way. Indeed, if a largest site belongs to F_h, the entire collection lies in that initial segment, where a signed fibre has at most 2|F_h| rows and an ordinary fibre at most |F_h|, by the Sidon role bounds. These are smaller than h+1.

Fix g≤h. The number of sites in S_g∩M_h in a shell of scale Y is bounded by a sum of three costs.

* Collections with no forced site and with 3k distinct variable sites, k=h+1. For the independent prehost at level h, the expected number of these collections up to vertex height 4Y is ≤C d^(3k)M^(k−1)(4Y)^α_h/k!, where M is the prehost's uniform expected proper-row count. This is (4) of [the fixed-cap proof](BoundedSignedMultiplicitySubrows.md), keeping the division by k! for unordered collections. The constant C is uniform in k: the dyadic sum for Σ p_x(1+x)^(−k(1/3−α_h)) has exponent 1/3−k(1/3−α_h)≥1/15. At a largest site x in [2Y,4Y], the added requirement that its coin pass level g multiplies each probability by u_g(x)/u_h(x)≤Y^(α_g−α_h). Thus the expected number charged to level g is ≤C' d^(3k) M^(k−1)Y^α_g/k!, for both signs together.
* Other slot-identification patterns without forced sites. The relevant valid Sidon patterns contribute polylog(Y) in expectation by the projected-rank bound in the fixed-cap proof. Ignoring the extra lower-level coin cannot increase this bound.
* Collections using any site of F_h as a forced variable. For these, list precisely the nonempty subset of sites fixed inside F_h, then enumerate the remaining assignment on the independent candidate host. In any proper disjoint pattern at least one variable is fixed, so all subsets of the remaining free columns satisfy α_h |J|−rank(J)≤0. This also holds on all subsets of an exceptional pattern. The resulting system is affine; the weighted dyadic pivot count is unchanged for each fixed right side. The cost is again polylog(Y) in expectation for every prescribed finite set F. The resulting almost-sure estimate is valid simultaneously for every finite set of integers by a countable intersection, so one can then use the actual F_h chosen from A. It is sufficient to count even configurations where the fixed site also passed its unforced coin.

For the first cost, consider the full independent tagged count in the shell, which dominates the count after restricting to A. Its variance is O_(g,h)(Y^α_h polylog Y): indicators for disjoint supports are independent, and dropping a lower-level tag can only increase the joint probability for overlapping pairs. Apply the joint-rank estimate in the fixed-cap proof. Since α_h≤1/3<2/5≤2α_g, Chebyshev makes the deviation o(Y^α_g) almost surely on geometric shells. The other costs are also o(Y^α_g) by Markov and geometric summability. This reasoning concerns the unconditional independent upper counts, so no independence is assumed after selecting A.

Choose d>0 so small that C' Σ_(k≥2)d^(3k)M^(k−1)/k! < c₀d/4. Almost surely, for each fixed g≤h and all sufficiently large shells, we have

    |S_g∩M_h∩shell| ≤ [C'd^(3k)M^(k−1)/k! + 2^(−h−4)c₀d]Y^α_g.     (1)

## Simultaneous activation of the levels

On this probability-one event choose a nondecreasing integer H(x)≥1 tending to infinity arbitrarily slowly, constant on each occupied shell. Choose its jump thresholds so that whenever the value on a late shell is J, the shell counts and (1) hold for every g≤h≤2J. Such a diagonal choice is possible because each finite list of bounds holds eventually. Early shells can be assigned H=1 without requiring any density estimates there.

Define B_g by including F_g and, among all remaining sites x of A, those satisfying both of the following conditions:

    U_x ≤ u_min(g,H(x))(x);
    x∉M_h for each min(g,H(x))≤h≤2H(x).

Increasing g can only enlarge the allowed coin event, shrink the range of marks being tested, and enlarge F_g. This proves nesting. Every site of A belongs to F_g for large enough g, proving exhaustion.

We check the multiplicity assertion by induction on g. Suppose a violating (g+1)-member collection has largest site x, and put J=H(x). If x∈F_g, the initial-segment bound already rules it out. If g≤2J, all its sites belong to S_g∪F_g, since the actual coin thresholds are at most u_g. Thus x∈M_g, one of the marks tested at x. If g>2J, then J<g. On [1,x] each member of B_g outside F_g also belongs to B_J: all those sites y have H(y)≤J, and the coin and mark tests at y are identical at levels J and g. By induction the unforced part contributes at most J representatives at that label. Any remaining representative meets F_g and there are at most 2|F_g|≤g/4 of these, by the Sidon positive and negative role bounds on all of A. Hence the full fibre has at most J+g/4<g+1 rows. This completes the induction for both signs.

On every sufficiently large shell for a fixed g we have H≥g. The losses from S_g are bounded by summing (1) over h=g,…,2H and are less than half its lower shell bound. Together with the upper bound and geometric summation this proves the claimed power with constants independent of g. For each fixed g and large shell B_g is contained in S_g apart from the finite F_g. A row in a target output range meeting a fixed site of F_g can affect more than one label. To retain the unique-row frequency estimate, count the relevant proper double collisions through such a site with that site prescribed, as follows.

## Fixed sites and unique-row frequencies

A fixed site in a proper row at label t leaves a sum or difference of two free sites. On the independent thinned host at exponent α=α_g, its expected weighted count is O((1+|t|)^(2α−1+η)), by the single-determined-large-site estimate used in the fixed-cap proof. A second prescribed site leaves at most one variable with weight O((1+|t|)^(α−1+η)); an all-fixed row has finitely many labels. These statements also hold for rows with a fixed-negative-site attachment, since only the translated label and finitely many sign choices change. Thus in disjoint proper double collisions, forcing any nonempty subset of the sites in a prescribed finite F gives a bound at least as strong as the existing O(T^(max(0,6α−1)+ε)) for pairs whose output has magnitude at most T. Each row's bound comes from summing only the still-free sites. The same argument handles two-site repeated rows, or one may use the lacunary comparability of signs for 2a−c.

For linked proper signed rows a+b−c=t and c+d−e=t, if c is prescribed, the bound from the two free pair convolutions is O((1+|t|)^(4α−2+ε)). If c is free, the two branches conditional on c have the original pair bounds, or the stronger single-free-site bounds at a translated t±c. When both sites of a branch are fixed it restricts c to one of finitely many translates of ±t. There the free c itself has weight O((1+|t|)^(α−1+η)) and the other branch's weight is bounded, giving cumulative O(T^(α+ε)); if c simultaneously occurs in both restricted branches only finitely many t are possible. For a branch with a single fixed site, its kernel is O((1+|t±c−a|)^(α−1+η)), which is bounded by the previous exponent 2α−1+η after a fixed translation. The same near/far decomposition from the fixed-cap proof applies. All constants may depend on F. A countable intersection again permits using the actual random finite prefix F_g. Monotonicity of the collision counts, the near-critical lower count for B_g at its own exponent, and its exact fibre cap give the stated unique-row frequency.

## Number of genuine B₃ colors

Every genuine B₃ subset up to X has size at most X^(1/5+o(1)) by [NoDenseB3Extraction.md](NoDenseB3Extraction.md), giving χ_g(X)≥X^(α_g−1/5−o(1)). For the reverse inequality we bound the maximum number of ordinary five-site and six-site triple conflicts through one vertex of B_g∩[1,X]. Both types have all distinct underlying sites and a nonzero coefficient at each site. Write Δ_r for this maximum at support size r∈{5,6}. We claim

    Δ_r ≤ X^(max(0,(r−1)α_g−1)+o(1)).                               (2)

Fix a site v and one conflict form through v. The remaining r−1 coordinates satisfy one affine equation with all free coefficients nonzero. Take m copies to bound the m-th moment of this rooted count on the independent thinned candidate host, without requiring v itself to be selected. For any pattern of shared sites across copies, project successively to each new block of equations at the columns not already used in earlier copies. This gives a lower rank bound equal to the sum of the separate ranks on those disjoint new column groups, by the same projection-and-kernel argument as in the fixed-cap proof. For one copy at any set of its free columns, the defect α_g|J|−rank(J) is at most max(0,(r−1)α_g−1), since the rank is one whenever the chosen set is nonempty. This bounds the joint defect by m times that quantity. The affine pivot estimate gives the m-th moment O_m(X^[m max(0,(r−1)α_g−1)] polylog X), uniformly in v. Any further sites forced by membership in a fixed F only reduce the set of free columns and do not weaken the bound. Union-bound over at most X choices of v, choose m sufficiently large for any desired positive exponent slack, and use Markov and Borel–Cantelli on dyadic X. This proves (2), again simultaneously over all finite F and in particular F_g.

Color independently with K=ceil(X^(α_g−1/5+ε)) choices. An r-site conflict is monochromatic with probability K^(1−r) and shares a vertex with at most rΔ_s conflicts of size s. In the asymmetric Lovász local lemma take the assigned probability parameters 2K^(1−r). The sum of these parameters over the neighborhood of any bad event tends to zero by (2): the six-site term has exponent 5α_g−1−5(α_g−1/5+ε), and the five-site term is smaller as well. Thus the product of the complements over neighbors is at least 1/2 for all sufficiently large X. The lemma supplies a coloring avoiding all conflicts. Since A had no nontrivial four-site or smaller equality, each color is genuinely B₃. Let ε↓0 to obtain the sharp exponent. Independently coloring dyadic shells with disjoint palettes gives one global coloring with the same exponent upper bound on each prefix.

Exhaustion by bounded-ambiguity levels does not give the unrestricted Erdős 41 theorem. Only the first level has genuine B₃ uniqueness and its growth exponent is 1/5.
