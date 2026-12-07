# Three consecutive circle sites bound the number of rotation classes in the plane

Let A be a finite planar set, D its number of distinct positive distances, and B any m≥24 distinct sites on a common circle of positive radius r about o. Put W=D+1. Let K be the number of equivalence classes of ordered pairs (p,q) of distinct sites in A with p,q≠o, where two pairs are equivalent if a single orientation-preserving rotation about o carries the first ordered pair to the second. Then

    m⁵ K ≤ 23,380,534,656 W⁶.

If s distinct positive outsider radii occur, K≥s(s−1). In particular, for s comparable to m this forces D ≳ m^(7/6), with no upper bound on how many sites lie outside the circle or how many chord values the core itself determines. For a pure count of outsider pairs no deletion of starts is necessary and the displayed factor can be halved. The earlier signed two-observer estimate is complementary, and can be considerably stronger when s is smaller or the internal chord palette is small. Replacing D by the canonical bound |rareDistances A|+⌊|A|/2⌋ is valid by the W50 FrequencyBudget theorem (indeed D is strictly smaller for n≥3).

## From six measurements to a finite set of spatial realizations

List the core cyclically. For a chosen ordered pair of observers (p,q), consecutive distinct core sites b₁,b₂,b₃ provide the six squared distances (|p−bᵢ|²,|q−bᵢ|²), i=1,2,3. Only accept triples disjoint from {p,q}. Fix one such six-tuple of real numbers, put o at the origin, and rotate b₁ to (r,0) by the unique orientation-preserving rotation. The other four points b₂,b₃,p,q furnish eight real coordinates. Two radius equations for b₂,b₃ and six given squared distances cut out a real affine algebraic set V by eight equations of degree two.

Each solution having all six joints o,p,q,b₁,b₂,b₃ pairwise distinct is isolated in V. Otherwise semialgebraic curve selection gives a nonconstant continuous motion issuing from it, preserving all nine rods of the K₃,₃ with parts {o,p,q} and {b₁,b₂,b₃}. The first joints o and b₁ remain fixed. Nonoverlap persists on a short initial subarc. Kovalev and Orevkov’s Theorem 1 classifies all flexible nonoverlapping planar K₃,₃ frameworks. The first Dixon case requires the three core sites collinear, impossible on a positive-radius circle. In the second case each part consists of corners of a rectangle and the rectangles share their center. The three core sites uniquely determine that center as o, which itself is a corner of the other rectangle. A rectangle with at least three distinct corners cannot have one at its center. Thus the normalized framework admits no flex. This uses the classification of actual real frameworks, including nongeneric placements, and applies even if the observers and o are collinear.

Each isolated real point is a connected component of V. Milnor’s Theorem 2 bounds the number of components of a real affine algebraic set in R⁸ defined by quadratics by 2(2·2−1)⁷=4,374. The full variety may contain overlapping or complex components of positive dimension; the argument only needs the isolated valid real points.

Choose one original ordered pair per rotation class. A normalized solution determines the rotation class of its observers, hence the chosen pair itself. Since its first observer is noncentral, the rotation from that chosen observer to its normalized location is unique. Its inverse recovers the first core site and its cyclic starting index. Thus each fixed six-tuple has at most 4,374 preimages among all valid triples for the chosen pairs.

## Counting small changes in distance rank

Order the global squared distance values together with zero, giving W labels. For a fixed noncentral observer p, the squared distance to a core point at angle θ has the form constant minus a positive multiple of cos(θ−φ). Its rank as one traverses the cyclically ordered sites therefore rises once and falls once, allowing flat steps. The sum of absolute rank changes around the discrete cycle is at most 2(W−1). One proof interpolates on the two arcs between the continuous maximum and minimum and uses the number of crossings of each successive rank threshold: each threshold is crossed at most twice.

For a fixed observer pair, define the cost of a cyclic triple to be the sum of the absolute changes of both ranks across its two adjacent edges. Each edge is counted twice, so the total cost of all m indexed triples is at most 8(W−1). At least m/2 triples have cost at most 16W/m. At most six starts contain one of the two observers among their three core sites. For m≥24, at least m/4 starts are both valid and of low cost.

A low-cost six-tuple is encoded by its initial two ranks and four signed integer changes. There are at most W²(2⌊16W/m⌋+1)⁴ codes. A noncentral observer has at least m/2 distinct squared distances to B, including zero if applicable, because a circle about it meets the core circle at at most two sites. Thus m≤2W and the number of codes is at most W²(34W/m)⁴. Counting valid starts in two ways yields

    mK/4 ≤ 4374 W² (34W/m)⁴,

as asserted. No global monotonicity common to the two observers, no incidence genericity, and no positivity assumption on individual rank changes are needed.

The orbit count is also expressible by the finite direction subsets Uₜ on each occupied nonzero radius: K is the sum of |Uₜ/Uᵤ| over ordered radius pairs, minus one diagonal direction per occupied radius. This expresses the new conclusion in the quotient notation used elsewhere in W50.

### Comparison with the earlier circle-to-generic-set theorem

Alex McDonald, Brian McDonald, Jonathan Passant and Anurag Sahay, *Distinct distances from points on a circle to a generic set*, INTEGERS 21 (2021), paper A55, Theorem 1, applies immediately after selecting one observer per occupied outsider radius (https://math.colgate.edu/~integers/v55/v55.pdf; https://arxiv.org/abs/2005.02951). For every ε>0 it proves that the number of distinct distances between those s sites and the m core sites is at least a positive ε-dependent constant times

    min(m s^(1/4−ε), (ms)^(2/3), m², s²).

In particular their published m^(5/4−ε) estimate in the balanced m≈s case is stronger than the seven-sixths exponent specialization displayed here. Substituting the canonical rare-distance budget gives R ≥ cε min(m s^(1/4−ε), (ms)^(2/3), m², s²) − ⌊|A|/2⌋. This older theorem must be credited for that unrestricted-radius specialization. Our orbit estimate controls the full count of directed rotation classes without selecting one point per radius, gives explicit finite constants, and uses a different rigidity argument. The separate W50 mixed bound retains the internal core chord count d. In particular, for d≤Km it gives an order m^(4/3) alternative when the first linear-density branch fails, an additional hypothesis absent from the 2021 theorem.

For further historical context on a circle subset and unrestricted external sites, see A. Sheffer, J. Zahl and F. de Zeeuw, *Few distinct distances implies no heavy lines or circles*, Combinatorica 36 (2016), 349–364, https://doi.org/10.1007/s00493-014-3180-6.

## Attribution and verification scope

The rigidity classification used above is M. D. Kovalev and S. Yu. Orevkov, *Complete bipartite graphs flexible in the plane*, Sb. Math. 214 (2023), 1390–1414, Theorem 1; arXiv:2212.11231 (https://arxiv.org/abs/2212.11231), DOI https://doi.org/10.4213/sm9867e. The component estimate is John Milnor, *On the Betti numbers of real varieties*, Proc. Amer. Math. Soc. 15 (1964), 275–280, Theorem 2 (https://doi.org/10.1090/S0002-9939-1964-0161339-9). For the special setting in which the observers themselves lie on an irreducible algebraic curve, stronger classical bounds may be available; for instance a line and a circle fall under Pach–de Zeeuw, https://arxiv.org/abs/1308.0177. The general result here allows arbitrary observer locations.

The W50 signed observer proof and its previous numerical alternative are preserved at 77891bc29dc9acb875314303105240b12af29891 and 5fff6929e1d9c2e6b41833c291161cad291a165a. The argument here is a conventional theorem using the two cited external results. The finite rank-counting and physical replay can be checked separately. No Lean formalization of the two external theorems is asserted.
