# Uniform sixth-moment near-uniqueness without a finite B₃ coloring

For every fixed 1/5<α<1/4 there is an infinite Sidon set E⊂ℕ with E(X)≍X^α and all the properties below.

* Its ordinary and uncancelled signed three-term multiplicities are at most two, including repetitions. Any two different ordinary or uncancelled signed rows of the same kind with the same label use six different sites.
* The six-site supports of its nontrivial ordinary triple collisions have uniformly bounded pair degrees. Any two prescribed sites belong together to at most D_α such supports in the entire infinite E.
* Every finite U⊂E of size m has O_α(m²) colliding ordinary labels, each with exactly two proper representations. In particular its fraction of nonuniquely represented ordinary triple rows is O_α(1/m), uniformly in the location and choice of U. Among the finite rank prefixes the least number of genuine B₃ classes in a partition is X^(α−1/5+o(1)). A subset of E with no six-distinct collision is already genuinely B₃.
* If F(θ)=Σ_(a∈E)w_a exp(2πiaθ) has arbitrary complex finitely supported weights and S_j=Σ|w_a|^j, then

      | ∫₀¹ |F(θ)|⁶dθ − (6S₂³−9S₂S₄+4S₆) | ≤ C_α S₃².

  After an affine change to the residue class 1 modulo 7, all mixed moments of degrees through six therefore converge to those of a circular complex Gaussian for **every** sequence of coefficient arrays with S₂=1 and max_a |w_a|→0. This is a uniform assertion about diffuse coefficients on arbitrary supports, despite the unbounded B₃ coloring requirement.

## Removing all five-site comparisons

Start with B₂ from [NestedSignedMultiplicityTower.md](NestedSignedMultiplicityTower.md), chosen inside the polylogarithmic-jitter independent host, and independently keep each site with probability (1+x)^(α−1/4). Conditional on the established shell lower bound for B₂, the thinned row has ≍Y^α sites per occupied shell of scale Y almost surely. Ignoring all prior deletions gives independent candidate probabilities w_x≪(1+x)^(α−1)(log(e+x))^K and Σ_(x≤Y)w_x≪Y^α; here w_x denotes a sampling weight only in this counting proof. The finite forced prefix at level two is empty in the nested construction. All preexisting Sidon, four-site, and two-representation caps are inherited. The absence of five-site comparisons can be imposed at negligible further cost. Each such ordinary comparison has one equation on at most five sites, with all coefficients nonzero after cancellation. On any nonempty set of its free columns the rank is one. The dyadic pivot bound of [BoundedSignedMultiplicitySubrows.md](BoundedSignedMultiplicitySubrows.md) therefore gives expected count O(Y^max(0,5α−1) polylog Y) through vertex height Y. This is o(Y^α) almost surely along geometric shells by Markov and Borel–Cantelli because α<1/4. Delete the largest site in every such comparison.

A nontrivial comparison of two uncancelled signed rows is also an ordinary three-term equality after moving their negative entries. If the resulting ordinary multisets agree, cancellation and the requirement that each negative site differ from both positive sites identify the original two signed rows. This can be seen by subtracting counts of each site: an uncancelled signed row has exactly one negative unit and a nonnegative positive multiset at all other sites. Thus a genuinely different pair of signed rows also uses six distinct sites.

## Bounded pair degrees

Take as a hyperedge each six-site support of an ordinary collision on the remaining row. Each support carries just one equality up to swapping the sides and permuting within them: every equal split has label half the common total of its six sites, and that label has at most two representations.

First any three specified distinct sites lie in O(1) edges, uniformly over the infinite row. There are finitely many orientations and slots for the three fixed sites in a comparison. The remaining three must have a prescribed ordinary or uncancelled signed label, up to a global change of sign. By the two-representation caps there are at most two possible unordered rows for that assignment, and finitely many orderings. Denote the resulting universal bound by D₃.

Fix an integer k>α/(1−4α). Mark the largest site of every configuration of k edges sharing two distinguished sites, where the four off-root sites of the edges are mutually disjoint. We claim the total number of these marks with largest site ≤Y is o(Y^α) almost surely. For each possible orientation the k equalities give k rows of a coefficient matrix. Every one of the four columns private to a branch is a nonzero multiple of that branch's coordinate vector. Each of the two shared columns has a nonzero coordinate in every branch. For any subset J of columns, let r count branches with at least one selected private site.

* If neither shared site is selected, the rank is r and |J|≤4r, so the defect α|J|−rank≤0.
* If a shared site is selected and r<k, the rank is at least r+1, because the shared column is nonzero on an unoccupied branch. Hence the defect is at most 2α−1+(4α−1)r<0.
* If all k branches contribute a private site then the rank is k and the defect is at most 2α+k(4α−1)<α.

These bounds include the two shared sites as genuine variable columns, so the search for the distinguished pair is already counted. Use the weighted dyadic pivot estimate and dominate all legitimate distinct-site configurations by their count on the independent host. The expectation is O(Y^H polylog Y) with H=max(0,2α+k(4α−1))<α. Geometric Markov summation gives the claim. Removing all these largest sites keeps ≍Y^α sites per late occupied shell, and therefore the desired counting estimates on every prefix.

Now fix any pair x,y of sites in the final infinite row. The four-site remainders of its incident edges have maximum matching number at most k−1; a larger matching would have been marked. The union of a maximal matching is a transversal of the family and has at most 4(k−1) sites. Each such site together with x,y meets at most D₃ edges. This proves the uniform pair degree D_α≤4(k−1)D₃.

Consequently any m-site subset spans at most D_α binom(m,2)/15 hyperedges. More precisely, every such ordinary colliding label w with its two disjoint proper triples U,V gives exactly nine different signed colliding labels w−u−v, u∈U and v∈V. Each has one signed row from each side, obtained by swapping the chosen sites. They are distinct by the Sidon property on U∪V. Every signed collision arises in this way, and the nine-label groups for different ordinary collisions are disjoint, since the cap of two signed rows permits no additional pair at any label. This gives the corresponding O(1/m) bound on the signed nonunique fraction when all three vertices are restricted to the same finite m-site U.

The lower coloring bound is E(X)/X^(1/5+o(1)), by the universal extraction obstruction on the original host A. The upper bound follows from the degree-moment estimate in [the tower proof](NestedSignedMultiplicityTower.md), with the independent site exponent there replaced by α: the maximum six-conflict degree through a fixed site below X is X^(5α−1+o(1)). The asymmetric local lemma reduces here to the ordinary single-size local lemma for six-site edges and yields X^(α−1/5+o(1)) colors. Dilation and translation preserve ordinary collisions and this coloring conclusion.

## The weighted estimate

Expanding ∫|F|⁶, the terms with the same multiset on both sides contribute exactly 6S₂³−9S₂S₄+4S₆. For each distinct six-site edge the two orientations and permutations contribute in absolute value at most 2(3!)² times the product of the six absolute coefficients. For one edge e, the geometric mean over its fifteen unordered site pairs of the quantities |w_a|³|w_b|³ equals ∏_(a∈e)|w_a|. By AM–GM and the global pair-degree bound,

    Σ_e ∏_(a∈e)|w_a| ≤ (D_α/15) Σ_(a<b) |w_a|³ |w_b|³ ≤ (D_α/30) S₃².

This proves the displayed estimate. At orders two and four the exact diagonal integrals are S₂ and 2S₂²−S₄ by orthogonality and Sidon uniqueness. Replace E by 7E+1. For nonnegative integers p,q with p+q≤6 and p≠q, equality between a p-term and a q-term sum is impossible modulo 7; hence the mixed integral ∫F^p conjugate(F)^q is exactly zero. Finally S₃²≤‖w‖∞² S₂², S₄≤‖w‖∞² S₂ and S₆≤‖w‖∞⁴ S₂. Under the stated normalization the balanced limiting moments are 1, 1, 2 and 6 at orders zero, two, four and six, as claimed. This proves convergence of these moments only, with no distributional central limit assertion.

The upper endpoint 1/4 of this construction has a necessary explanation inside this host. If a set with m sites has only six-site conflicts and uniformly bounded pair degree, it has O(m²) hyperedges. Retain sites independently with probability c m^(−1/5), then delete one site per surviving edge. For small c the expected number left is ≫m^(4/5), giving a true B₃ subset of that size. Since every genuine B₃ subset in A up to X has size at most X^(1/5+o(1)), such a row cannot grow with an exponent larger than 1/4. The endpoint with a bounded pair degree is left open here.
