# A sharp finite bound on missing positive diagonal signed labels

For an ordinary B₃ row A⊆ℕ write J(A)={2a−c:a,c∈A}⊆ℤ. Fix an integer H≥1 and n=|A∩[0,H]|. Then

$$
|[0,H]\setminus J(A)|\ \ge\ L(n)=2{n\choose3}-\sum_{i=0}^{n-1}\lfloor i^2/4\rfloor.
$$

For n=2m this is m(m−1)(4m−3)/2; for n=2m+1 it is m(4m²−m−1)/2. In particular L(n)=n³/4+O(n²). For every n there are an integer H and an actual infinite ordinary B₃ row attaining equality. If a(H)≥λ H^(1/3) for 0<λ≤1, one has the scale-sensitive improvement
$$
|[0,H]\setminus J(A)|\ \ge\ L(n)+\frac{n^3}{192J^2},\qquad J=\lceil3\log_2(24/\lambda)\rceil
$$
as soon as H≥2^(J+1) and n≥16J. In particular ordinary one-sided natural density one of J(A) suffices for a(H)=o(H^(1/3)).

## Counting signatures

Every three distinct vertices have three signed outputs, corresponding to the role of the negative vertex. They are all different across the entire collection of triples and each is outside J(A). Indeed a+b−c=d+e−g with disjoint negative sites from their positive pairs forces c=g by the B₃ multiset identity, followed by equality of positive pairs. A proper signed output cannot be a vertex by Sidon. This prevents all global diagonal representations, even those with sites beyond H.

Attach to every prefix vertex x its radius min(x,H−x) and its half (left or right of H/2, assigning a possible midpoint either way). Sort by nondecreasing radius, breaking ties in any fixed way. Each triple has at least one signed output inside [0,H] because x+z−y∈[x,z] for x<y<z. It has at least two whenever the two vertices with smallest radii lie on the same side. If the three are on the same side, write them in the left half using reflection if needed: y+z−x is also ≤H and ≥0. Otherwise the two on the same side are the majority and the minority vertex has largest radius. Reflect if necessary so the majority are left vertices a≤b≤H/2 and the minority is H−c with c≥b. Then H−c+b−a also belongs to [0,H], in addition to H−c−b+a. Both are nonnegative because c,b≤H/2.

For a fixed last radius with i earlier sites, exceptional triples must pick an opposite-side pair from those i sites. There are at most floor(i²/4) such pairs. Counting two outputs per triple and subtracting this upper bound for the one potentially lost output proves L(n). The polynomial expressions follow by pairing indices 2j and 2j+1 in the sum.

## Exact extremizers

Let H=16^(n+1) and take one site at radius 16^i for 0≤i<n, alternately at the left and the right endpoints. These n sites form an ordinary B₃ set: in a signed comparison of triple sums the separate H and 16^i digits have coefficients of magnitude at most three, so reduction modulo successive powers of 16 recovers every site's multiplicity. The sum of all three radii of any tested triple is below H, and its largest radius exceeds the sum of the other two.

An all-one-side triple then has exactly two interior outputs. For a mixed triple with majority left at radii a<b and minority right at radius c, the three possible outputs are a+b+c−H, H−c−b+a and H−c+b−a. The first is negative, the middle is inside, and the last is inside precisely when c≥b−a, equivalent here to c being the largest radius. Reflection handles majority right. Thus exactly one interior output is lost precisely when the first two radii have opposite sides. Alternation realizes floor(i²/4) such pairs at every rank. The number of forced interior off-diagonal labels is exactly L(n).

Now fill every other integer of [0,H] already lacking a signed representation using the remote diagonal extension of PrescribedSignedDiagonalBasis.md, with every step base p>2H and sufficiently large for its current finite row. Existing signed nonvertex labels of unequal-positive type are exactly the L(n) forced holes and cannot change type. Already represented diagonal labels need no action, and each remaining target is filled with its own equal-positive representation; no other new output can enter the interval. Each new vertex is above H. Extend indefinitely by the same construction, preserving all types and the exact prefix cardinal. Thus the hole count itself attains equality, rather than only an intermediate count of signed tickets.

## Extra holes under a critical cubic count

On each half of [0,H] put the points with boundary radius in (H/2^(j+1),H/2^j] in bin j, for j=1,…,J. Assign the midpoint consistently and endpoints of bins to just one bin. Any three in a common bin share a side and have span at most their least distance to either boundary. Hence all three signed outputs are inside [0,H]. Each such triple contributes one extra beyond the two credited in the lower bound.

The uncovered endpoint strips have lengths H/2^(J+1). An interval of length ℓ contains at most 3(ℓ+1)^(1/3) B₃ sites by counting distinct triple sums within an interval of length 3ℓ. For H≥2^(J+1), the total excluded from the two strips is at most 6·2^(−J/3)H^(1/3)≤n/4. There are at most 2J bins, so the sum of max(r−2,0) over their occupancies r is at least 3n/4−4J≥n/2. By convexity and binom(r,3)≥max(r−2,0)³/6, at least n³/(192J²) common-bin triples remain. This gives the displayed strict improvement on any cubic-density scale. No universal bound requires that such scales recur with positive lower frequency.
