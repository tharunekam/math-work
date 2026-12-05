# Tame poles and arbitrary fixed negative Frobenius shifts

Fix k≥1 and D=2^k. For each m let q=2^m and let the permutation exponent on GF(q²) have ground residue −D modulo q−1 and unit-circle residue one modulo q+1. Its reciprocal has the same differential uniformity. Put a=2^{v₂(m)}, so m=ap with p odd.

The uniformity is at least six once m is sufficiently large relative to k in each of the following cases:

1. m is odd, or v₂(m)=1 or 2, with **arbitrary** fixed k.
2. 3 does not divide k, with **arbitrary** m.
3. More generally, for any fixed k and any dyadic a≥2 dividing k, the conclusion holds when 3 does not divide k/a. If a does not divide k and a≥2 the norm-kernel exclusion holds immediately in that degree.

In particular **every fixed k not divisible by 24** is excluded for all sufficiently large half-degrees. For the first four k, all remaining finite half-degrees are classified in ../fixed-shifts/FOUR-FIXED-SHIFTS.md.

An explicit common cutoff in the asserted ranges is given by

    2^m+1 > 2g₃·2^(m/2) + 2d³,
    d=2D²+12D+2,   g=D−1,   g₂=2dg+(d−1)²,
    g₃= d g₂ + d²g + (d−1)(d²−1).

For an inadmissible a (a does not divide k), the divisor 2^{2^{v₂(k)}}+1 divides both 2^k+1 and q−1, so the earlier norm-kernel bound is already at least ten. In the proof below assume a|k. The small values k=1,2,3 use the earlier explicit specialization and kernel bounds.

## A uniform constant-field bound

Work over F=GF(2^a) with any C in F of absolute binary trace one. Take the folded curve, A-map, involution and open ordered triple cover of ../FOLDED-COVER.md, with D=2^k. Its genus, degree, finite étaleness and recovery of physical points are unchanged. The Hasse–Weil bound above is valid over every GF(2^m) containing F with odd degree p as soon as a geometrically irreducible separated-triple component over F exists. The following descent bound applies to **every** geometric component when D≥16:

    its Frobenius period over F divides 2(k/a)(2^a+1).

At A=∞ the two poles above X=0 and X=∞ have total ramification mass w=10D+2. Every other point is at V=X²+X+C=0, has odd ramification index e=D+1, and is therefore tame. Consider the normalization Z of any geometric triple component and the places above ∞. Give each place weight its ramification index to the A-line divided by deg(Z/A). Under each of the three coordinate projections this pushes forward to the same distribution on the original curve: the ramification indices multiply in towers and their sum over any geometric place is the degree. Each coordinate therefore hits a wild pole with probability w/d. As 3w<d for D≥16, some triple branch lies entirely over tame coordinate poles. The coordinates may meet at ∞; their distinctness on the original open component suffices.

Let R be the extension of F of degree 2(k/a)(2^a+1). It contains GF(2^{2k}), hence every (D+1)-st root of unity. At a tame pole one has t₀^D=t₀+1, X₀²+X₀=C and s₀=t₀²+t₀ lies in GF(D)*. In particular t₀ is in GF(2^{2k}) and X₀ in GF(2^{2a}). The uniformizer V satisfies

    (A V^e)(0) = s₀^(3D+1) X₀².

Every element of GF(D)* has an e-th root in that field since gcd(D−1,D+1)=1. Factor X₀ into an element of GF(2^a)* and a root of unity of order dividing h=2^a+1 using the coprime factors 2^a−1 and 2^a+1. Write Q=2^{2k}. Both e and h divide Q−1, and h divides 1+Q+⋯+Q^(h−1). Therefore eh divides Q^h−1=|R*|. Every h-th root of unity has an e-th root in R. This proves that all displayed leading units are e-th powers there.

X and t have formal power series over R in V at each of these places, by the unit derivatives of X²+X+C=V and t^D+t=X+C/X. Adjoin z with z^e=1/A. Since e is odd, Hensel's lemma applied to V/z gives every branch expansion in R[[z]], with its leading coefficient an e-th root of the displayed unit. On the selected all-tame branch, the three coordinate series are consequently fixed by the |R|-Frobenius acting on coefficients. Their identities determine the geometric triple component through its generic point. Thus this component is fixed over R, proving the period bound even if some coordinate points coincide in the special fibre.

If a finite extension of F of degree h₀ coprime to this period bound supplies a separated triple on the same fixed-C cover, its component is fixed by both Frobenius powers and hence defined over F. Its rational points over GF(2^m) then supply six distinct physical inputs by the folded recovery and the displayed Hasse–Weil estimate.

## Transporting a prime-degree witness

In a test field K=GF(2^{ap₀}), write l=k/a. The power t↦t^D depends on l modulo p₀. The two residues l and −l also give equivalent fixed-C tests. To see this, let y be the physical derivative target for d and let y'=y^(−d⁻¹) be the normalized target for the inverse permutation, obtained by replacing each x with x^d/y. The datum C is the norm of Y=y² divided by its squared trace. With u=Y^(q−1) this is u/(1+u)². Since d⁻¹≡1 mod q+1, the inverse target replaces u by 1/u and leaves C unchanged. If y is outside K so is y'. The exact folded inverse recovers a separated triple on the other orientation. This also works when the initial C is selected to match a known family of physical targets.

## Every shift over odd half-degrees

Take a=1,C=1. For k=1 the fixed-C cover has a triple at every odd prime degree p₀ other than possibly 3,5,11. At p₀≥35 this is the genus argument for the descended component in ../fixed-shifts. For primes 7,13,17,19,23,29,31 actual parameters are in that packet. For k≥4 consider a prime p₀ outside S={2,3,5,11} dividing k−1 or k+1. The parameter is then a seed up to inversion, and p₀ is coprime to 6k. Descent applies. Any remaining k>1 has both neighbors supported on S. The finite Pell enumeration and its independent exact replay are in ../pell. The 22 such indices are

    2,3,4,5,7,9,10,11,17,19,21,23,26,31,49,65,89,109,161,199,241,485.

None is divisible by both 13 and 17. At degree 13 and at degree 17 every nonzero shift modulo that prime has a fixed-C physical triple. The raw inputs for the positive representatives through half the prime are in orbit-seeds.json, with inversion covering the other half. At least one of those prime degrees is thus coprime to 6k and provides the required anchor.

## Dyadic base degrees two and four

For a=2 take C=ω in GF(4), and for a=4 take the coefficient-field element v³ of ../fixed-shifts. The l=1 fixed-C seeds have a triple over every odd prime degree p₀. They are supplied by the first folded-cover theorem and its extension over GF(16): the finite cases use explicit coordinates and all larger ones follow on the same fixed-C component.

For a=2 only primes dividing 10l matter for descent. An odd prime outside {2,5} dividing l±1 immediately gives a seed. In the residual case both neighbors are {2,5}-smooth, hence occur in the independently enumerated list for {2,3,5}. Its 13 values have no multiple of 7·11. The finite orbits at each of p₀=7,11 contain triples for every nonzero shift. One of these primes supplies descent.

For a=4 the base bound is 34l. A prime outside {2,17} dividing l±1 suffices. For l≥2, if both neighbors are {2,17}-smooth, an even l would require odd powers of 17 (allowing one) separated by two, which is impossible. For odd l the two half-neighbors are consecutive coprime {2,17}-smooth numbers. They are 1,2 or 16,17. Indeed 17^b+1 has binary valuation one, and for 17^b−1 a power of two, an even b is impossible because 17^(b/2)+1 has binary valuation one and exceeds two. An odd b leaves the odd factor (17^b−1)/16, which equals one only for b=1. Thus l=3 or 33. Both use p₀=5, which is coprime to 34l and has certificates for either nonzero shift up to inversion. The separate case l=1 uses the seed itself.

## Larger dyadic base degrees

Let a≥2 be any power of two dividing k and suppose 3 does not divide l=k/a. The normalized exponent over GF(2^{6a}) is one of the two sextic powers with ground residue −2^a or −2^{2a}. The constructive theorem in ../../sextic/ALL-SEXTIC.md gives a six-input fibre at a target in GF(2^{2a}) outside GF(2^a), in both orientations. The target has squared trace-normalized norm C in GF(2^a) of absolute binary trace one; see ../../sextic/DISTINCT-TARGETS.md. Its three pairs therefore give a fixed-C folded triple over GF(2^{3a}). As a is even, 3 does not divide 2^a+1, and by assumption 3 does not divide l. The test extension degree 3 is coprime to the period divisor. This descends a component over GF(2^a) irrespective of the size of a. In this argument C may depend on a; the common genus bound does not.

Finally, when 24 does not divide k, either 3 does not divide k or 8 does not divide k. In the latter case every admissible dyadic base degree divides four. This proves the asserted all-half-degree corollary.

The argument concerns fixed shifts and an explicit dimension threshold. The existing exact computations remain needed when m is small relative to k. The conclusions here are mathematical, with exact finite witnesses. They are distinct from a formal verification of the full root statement.
