# Four circle measurements force a mixed internal–cross distance product

Let B consist of m≥2 sites on a circle of positive radius r about o. Choose one observer q from each of s different positive radii about o other than r. The observer locations are otherwise unrestricted. Let d count the distinct positive chord lengths within B and X count all distinct distances from B to these selected observers. Then

    m⁴ s ≤ 5184 (d+1)² X²,
    (d+1) X ≥ m² √s / 72.

Consequently, for any finite set A containing B and the observers, with D distinct positive distances and R canonical rare distances, we have

    D+1 ≥ m s^(1/4)/√72,
    m⁴ s ≤ 5184 (R+⌊|A|/2⌋)⁴  when |A|≥3.

The number s can be the full number of occupied positive outsider radii. The configuration may have arbitrarily many further sites at the same radii. When d≤Km, the first conclusion also gives the genuinely bipartite estimate X≥m√s/(72(K+1/m)). For balanced s≈m and a core with O(m) chord lengths this forces Ω(m^(3/2)) distinct core-to-observer lengths. The case s=0 is immediate.

## Count small changes in the two physical rows

Use squared lengths to order both distance palettes. Write U=d+1 for the core spectrum including zero and V=X for the strictly positive observer spectrum. Both are at least m/2: for a noncentral pin a prescribed distance is attained at at most two points of the core circle. For the internal row the value zero is permitted, including when a core pin is also one of the observed sites.

For each p∈B and each selected q, traverse the m consecutive core pairs (bᵢ,bᵢ₊₁), with indices cyclic. The ranks of the p-to-core squared distances in the U old values have total cyclic variation ≤2(U−1). This follows from the squared cosine law: for each gap between two successive ranks, the set of circle sites on one side of this distance threshold is a circular interval. Its cyclic indicator changes at most twice. The q-row has total variation ≤2(V−1) for the same reason, regardless of its angular offset.

For each row, at most m/4 indices have absolute rank jump greater than 8U/m or 8V/m, respectively. Thus at least m/2 indices have both jumps small. Encode such an index by the initial two ranks and the two signed changes. There are at most

    U V (2⌊8U/m⌋+1)(2⌊8V/m⌋+1) ≤ U V (18U/m)(18V/m)

codes, because m≤2U and m≤2V. Each code determines the four actual squared distances to the two successive sites.

## Each four-measurement code has at most eight realizations

Translate the center to zero and apply the unique orientation-preserving rotation taking the first core site bᵢ to (r,0). In these normalized coordinates perform three intersections of circles:

1. The pin p lies on the known core circle and at the first prescribed p-distance from (r,0). The centers are distinct, so there are at most two possibilities.
2. For each p, the second core site bᵢ₊₁ lies on the core circle and at the second prescribed p-distance from p. Again the centers are distinct, since p is on a circle of positive radius.
3. For each preceding choice, the observer q lies at its two prescribed distances from (r,0) and bᵢ₊₁. These centers are distinct because m≥2 and the cyclic ordering visits distinct sites.

This gives at most eight normalized triples (p,bᵢ₊₁,q). For any such triple, |q| identifies the original chosen observer. Its nonzero vector and its normalized vector determine the rotation uniquely. The inverse rotation therefore recovers p and the starting core site, and hence the index and the whole original triple. The bound remains valid for tangencies and zero internal measurements.

There are m·s pin–observer choices and at least m/2 admissible starts for each. Hence m²s/2≤8 U V(18U/m)(18V/m), proving the result. The canonical frequency consequence uses the stock-verified strict inequality D<R+⌊|A|/2⌋, so D+1 is bounded by that same integer.

## Scope and earlier work

McDonald, McDonald, Passant and Sahay, *Distinct distances from points on a circle to a generic set*, INTEGERS 21 (2021), A55, Theorem 1, prove a bound with an ε-dependent constant on the cross spectrum alone: X ≳ε min(m s^(1/4−ε),(ms)^(2/3),m²,s²). Their theorem applies to precisely the selected observers above. The uniform global bound here uses the old distances as well as the cross distances. The product inequality records exactly what is available if only the old palette size is supplied. Source: https://math.colgate.edu/~integers/v55/v55.pdf and https://arxiv.org/abs/2005.02951.

The W50 predecessor at 77891bc29dc9acb875314303105240b12af29891 counts intersections between two differently scaled observer palettes, using a signed angular argument and bounds on internal angular differences. The second-moment refinements are at 5fff6929e1d9c2e6b41833c291161cad291a165a. The more general directed-pair rotation-class bound at 2e4d1f2762df7c42a7adf2d648a7e059ec2bcdaf deals with pairs of observers whose two radii may both vary. Choosing one pin on the original circle here allows the elementary three-circle-intersection argument with just four measurements and no rigidity classification or algebraic component theorem.

This is a conventional finite Euclidean proof. A native Lean grade of any separate arithmetic component is evidence for that component only.
