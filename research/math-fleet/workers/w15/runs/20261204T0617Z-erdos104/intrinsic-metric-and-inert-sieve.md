# Intrinsic arithmetic metrics and a sieve independent of split denominators

Fix a positive radius ρ and a finite planar set P of n sites. The third-moment chord-spectrum theorem bounds the number of qualifying circles by C exp(Cr) n^(5/3) when their squared chord lengths, divided by ρ², belong to {2−g−g⁻¹:g∈Γ}, for a common rank-r group Γ of unit complex numbers. Its one-chord refinement suffices when only one pair in a rich circle is known to meet that condition. Below the stated all-rich-circle applications meet the condition on every intersecting pair. Rescaling the planar coordinates by 1/ρ reduces the combinatorial estimate to radius one.

## A field determined by squared distances

Suppose all pairwise squared distances of P lie in a number field K embedded in R. No arithmetic assumption on the given Cartesian coordinates or on the absolute location of P is necessary. A collinear P has no rich circle. Otherwise translate to put an anchor at zero and choose independent differences u,v, regarded as complex numbers. Let G=(h_ij) be their positive definite Gram matrix and Δ its positive determinant. All entries of G lie in K by polarization. For every other difference x from the anchor, its dot products with u and v lie in K by the same identity. The invertible Gram system gives x=a u+b v with a,b∈K.

Write w=v/u as complex division. Its real part is h₁₂/h₁₁ and its imaginary part is the signed square root of Δ divided by h₁₁. Thus the entire configuration after this complex similarity lies in one field

    L=K(w)=K(√(−Δ)).

This is a quadratic extension, imaginary at the chosen real place. Its quadratic involution is complex conjugation in this embedding. A different K-basis of the same displacement plane changes Δ by a nonzero square; the extension is independent of this choice. For a rich circle its center has coefficients in K in this same affine basis: subtract the three squared-radius equations to get two independent linear equations for the center, with Gram entries in K. Its squared radius belongs to K as well. Ratios of two radial directions g therefore belong to L, have relative norm one and satisfy

    g+g⁻¹=2−m/ρ²,   where m is their squared chord length.

It is enough that the normalized squared chord lengths of the pairs being counted are S-integers of K, for a finite set S of finite places; the site coordinates in a lattice basis need not all be S-integral. The monic trace equation makes g and g⁻¹ integral above all places outside S. Let r₂(K) be the number of conjugate pairs of complex embeddings of K, let t be the number of real places of K which split into two real places of L, and let s count the finite places of S splitting in L. The rank of the norm-one S_L-unit group is exactly

    r₂(K)+t+s.

In fact L has 2t real places and r₁(K)−t+2r₂(K) complex pairs. Subtract the two Dirichlet S-unit ranks; the norm map into the K-S-units has image containing their squares, so the difference is the kernel rank. The splitting real places are precisely those with σ(Δ)<0. In particular t=0 for a form positive definite at all real places. Apply the chord-spectrum estimate with this rank. When the physical coordinates are already in K² one may instead use K(i), imaginary at all real places, yielding the earlier rank r₂(K)+s. All constants in the combinatorial estimate are independent of heights and of the field degree apart from the displayed rank.

At a nonsplit finite place of K the unique extension valuation is fixed by the involution, so the norm-one identity itself gives valuation zero for g. At a split place the two valuations are opposite. If either is nonzero with magnitude e, then v(g+g⁻¹)=−e and consequently v(m/ρ²)=−e. Thus the finite places which can contribute new rank are exactly the split denominator places of actual qualifying chord lengths, not every prime in a coordinate presentation. Arbitrarily many nonsplit places or places dividing coordinate denominators only may be ignored.

There is also a direct criterion with no common number field assumption on the sites. If a normalized squared chord length is an algebraic integer all of whose conjugates lie in [0,4], then every root g of g²−(2−m/ρ²)g+1 is an algebraic integer and every conjugate has modulus one. By Kronecker's theorem it is a root of unity. The common group of all complex roots of unity has rank zero, independent of the degrees or fields of the individual chord lengths. The chord-spectrum bound thus applies whenever the qualifying chords have this property. The separate near-linear theorem for totally real algebraic-integer Cartesian coordinates uses additional coordinate restrictions.

## Independent local supports and exceptional pins

The fixed-rank proof does not require the same set of split denominator places at every site. For example suppose P is contained in a union of J groups O_(K,S_j)² in Cartesian coordinates. Each S_j may invert arbitrarily many nonsplit primes, and contains at most s split places of K(i)/K. The union of their split supports can be much larger than s. For three fixed anchors choose one site group for each. For a neighbor in group j and each anchor, all normalized squared distances at radius one are integral outside the union of those two site supports. For admissibility in this argument use the graph of pairs that actually occur on rich unit circles; each pair's radial ratio is in K(i) even when its third site belongs to a different group. The three phase variables for that neighbor thus lie in the norm-one group for the union of its group and the three anchor groups, of rank at most r₂(K)+4s. The three-anchor torus argument applies within the neighbor group, uniformly for these fixed anchors. Summing its isolated exceptions over j gives J exp(C(r₂(K)+4s+1)); the candidate circles and the collinear midpoint exception depend only on the anchors. The third-star estimates therefore yield

    U(P) ≤ C exp(C(r₂(K)+4s+1)) J^(1/3) n^(5/3).

In particular fixed per-group rank and J=o(n) suffice for o(n²). The groups can invert completely different split places and the sizes of the pieces need not be comparable. The estimate uses necessary pair conditions only, so applying the star argument to the graph of actual rich pairs causes no implication in the wrong direction.

More generally the local ingredient is a bound on the number of bounded-rank unit groups needed to cover the three phase variables for common neighbors *after the three anchors are fixed*. Multiplying the exceptional-point estimate by that number is valid; no uniform conclusion follows just from a separate unrelated group for each individual neighbor when that number can be n.

## Finite-field sieve with unrestricted global split support

The following independent bound has no split-prime rank or denominator-height condition. In the intrinsic Gram coordinates above, choose any finite collection V of odd unramified inert places of L/K at which the selected Gram form G/ρ² is integral and nondegenerate and the point coefficients a,b are integral. At such a place the reduction of the binary form is anisotropic: minus its determinant is a nonsquare in the residue field. Write q_v for the residue-field size and set

    N=∏_(v∈V) q_v²,     θ=∏_(v∈V) [1+(q_v+1)²/2]/q_v².

Let w_x be the empirical fraction of P in each class x of the product of the residue planes, including empty classes with weight zero. Then

    U(P) ≤ (n²/3) min(1, θ N max_x w_x, √(θ N Σ_x w_x²)).

Indeed, every radial ratio of an actual rich pair is integral and invertible at the inert place, even if its circle center is not integral. Its reduction belongs to the norm-one circle of order q_v+1 in the quadratic residue extension. The map g↦2−g−g⁻¹ has exactly (q_v+3)/2 image values because its fibers are inverse pairs with two fixed elements, 1 and −1. Zero is among its outputs. A nondegenerate anisotropic binary quadratic form over this odd finite field is a nonzero scalar times the quadratic extension norm in suitable linear coordinates. A nonzero value has q_v+1 preimages and zero has only the zero vector. Hence the allowed difference residues number exactly 1+(q_v+1)²/2 at v. In the product plane the necessary difference set has size θN. For each pin, the total mass of sites in a translate of this set is at most θN max w and also at most √(θN Σw²), by Cauchy–Schwarz. Summing over pins bounds ordered eligible pairs even if two distinct sites reduce to the same residue. Each rich circle contributes at least six ordered pairs, and each ordered pair of distinct sites lies on at most two circles, giving the factor 1/3. The degree, denominators and sizes of the untested split supports do not enter.

For Q(i) one can take good primes p≡3 mod 4 at which all rational Cartesian coordinates are integral. If all p≥7, each factor θ_p≤33/49. Along a sequence with |V|→∞, the squared-mass criterion θ N Σw²→0 is enough for U=o(n²), even when split denominator support grows arbitrarily fast. In particular bounded normalized collision mass NΣw² suffices. This is a modular distribution hypothesis; rationality by itself does not ensure it. Conversely U≥δn² forces NΣw²≥9δ²/θ and N max w≥3δ/θ at every eligible choice of V. An exceptional set of e sites may be removed before the sieve at a cost of at most e(n−1) rich circles.

The modular alternative allows actual coordinate supports far beyond any cardinality bound. For instance, for a squarefree product M of distinct inert rational test primes, take one rational site for each Gaussian residue class (u,v) modulo M. Give each site a distinct split prime denominator D>2M, and choose a∈[1,M], b∈[0,M−1] congruent to uD and vD modulo M. The sites (a/D,b/D) lie in a bounded square; their first coordinates have reduced denominator D. They realize perfectly uniform residue weights and about n=M² distinct split denominator primes. Each D can instead be a product of arbitrarily many split primes all greater than 2M; its first-coordinate numerator a is then automatically coprime to D. This example illustrates compatibility of modular distribution with wide denominator support, without asserting a lower bound on its count of circles.

## Sieve after normalizing the first differing digit at an inert prime

Retain the intrinsic distance field K, its quadratic extension L=K(√(−det G)), squared radius ρ²∈K, and the K-coordinate sites defined above. Put H=G/ρ², so H measures squared distances in radius-one units. Choose an odd finite place v at which H is integral with unit determinant and has anisotropic reduction. This implies that L/K is unramified inert there. No v-integrality of the site coordinates is required. Fix a uniformizer π_v in the local field and write q_v for the residue cardinality.

Choose any base site p₀. For at least two distinct sites let e_v be the minimum of all coordinate valuations of p−p₀ over the nonzero differences, treating zero coordinates as having valuation infinity. Equivalently take the minimum over all pair differences: the ultrametric inequality gives the same integer. Define the finite-plane residue label

    r_v(p)=reduction of π_v^(−e_v)(p−p₀).

This makes every label integral and at least two labels distinct. The normalization may be chosen separately at each place. Changing a uniformizer changes all nonzero normalized residues by the same unit scalar to the power −e_v. As the e>0 norm test is a square-class test, and the e<0 test is equality, neither classification changes; for e=0 the uniformizer never enters. Let B_v be the following necessary set of differences r_v(p)−r_v(q) between two contacts of any rich circle:

* For e_v<0, only the zero residue is allowed.
* For e_v=0, allow the q_v-plane differences whose H-norm is in the norm-one trace spectrum {2−z−z⁻¹:z∈F_(q_v²), z^(q_v+1)=1}. The fraction allowed is θ_v=[1+(q_v+1)²/2]/q_v².
* For e_v>0, allow zero and the nonzero differences d whose H-norm belongs to (det H) times a square in F_(q_v)^*. The fraction allowed is (q_v²+1)/(2q_v²).

For the proof consider a nonzero reduced difference d. The actual difference is π_v^e v₁ for a primitive integral local vector v₁ reducing to d. By anisotropy, the normalized squared chord M=H(π_v^e v₁) has valuation exactly 2e. The ratio g of the radial vectors is in L, has norm one and trace 2−M. The unique extension valuation at an inert place is fixed by conjugation. Thus g is a local unit and M is integral, immediately excluding e<0. The case of a zero difference label has deliberately been admitted in all three tests, even when its two underlying sites are distinct. The e=0 trace calculation is that of the preceding sieve; its counting uses the fact that every nonzero value of an anisotropic binary quadratic form has q_v+1 preimages.

When e>0, write h for the vector of K-coordinates of the circle center relative to one endpoint of the chord, and v_actual for the unscaled pair difference. Writing ⟨ , ⟩_H for the bilinear form, both H(h) and H(h−v_actual) equal one, so M=2⟨v_actual,h⟩_H. The two-dimensional identity H(v_actual)H(h)−⟨v_actual,h⟩_H²=(det H)det(v_actual,h)², multiplied by four, now gives

    M(4−M) = (det H) (2 det(v_actual,h))².

Modulo v one has 4−M≡4. After dividing by π_v^(2e) the left is a unit and its residue is 4 H(d), while the right is det(H) times the square of a local unit. Hence H(d)/(det H) is a nonzero square. There are exactly (q_v−1)/2 allowed nonzero norm values, each with q_v+1 preimages. This proves the claimed fraction including zero. The sign of the determinant is accounted for by the displayed Gram identity.

For a finite list of these places form the product residue labels, of total space size N=∏ q_v², let w_x be their empirical probabilities, and let θ=∏ |B_v|/q_v². For each pin the allowed partners are in a translate of the product of the B_v, so the same proof gives

    U(P) ≤ (n²/3) min(1, θ N max w_x, √(θ N Σ w_x²)).

The bound uses no independence assumption about the actual reductions: the measured joint probabilities w_x carry all their dependencies. Each prime may have arbitrarily large coordinate denominators or common coordinate divisibility. In particular infinitely many different split denominator primes outside the chosen tests are harmless to this distributional implication. An unconditional conclusion for arbitrary P would still require controlling its normalized joint residue distribution or treating highly concentrated configurations by a different argument.
