# All-scale growth with exactly triangular cross-block pair correlations

For each fixed 0<α≤2 there is a globally maximal infinite B₃ set with positive critical counting density on an unbounded sequence of endpoints, and the exact triangular two-pair discrepancy law of *AllStrideAntipodalCrossPairs.md* on those prefixes at strides s≍n^α. One may at the same time attain the exact lower logarithmic counting exponent
```
α/(6+α)        for 0<α≤1,
1/7            for 1≤α≤4/3,
1/(3(1+α))     for 4/3≤α≤2.
```
At this displayed exponent β the constructed row even satisfies A(X)≥c_α X^β for all sufficiently large X. These are attained exponents for this sequence of stages. No extremality over all constructions is asserted.

Use the split raw digits of *AllStrideAntipodalCrossPairs.md*. Move the exponent parity tag into the halved-log digit by replacing Z with Z*=Z+Cη, C=(4L+16)p and B=16C. All exact decoding arguments remain valid. After dividing out the stride and reducing modulo B, ΔZ*=k for the tested |k|≤Lp. The bounds on the halved logarithms imply Δη=0 and ΔZ=k; for exact triple comparisons use k=0. Each antipodal pair still has constant η-sum.

For s≤64p place the full centered U in the top digit, using
```
V_l+s[Z*+B(V_h+H(U+8p·sign U))].
```
The top sign marker introduces a macroscopic central gap. In decoding, equality of the signed lift sums also gives equality of their raw U sums, since possible differences of raw triple sums have magnitude <8p. Within the negative half and within the positive half the bins for successive U have physical width comparable to p², with one site per bin. The constants here and below may depend on L.

For s>64p set Q=8p and take D the largest odd integer ≤1+s/(128Q). Replace the centered split of the nonzero U by U_h=sign(U)ceil(|U|/D), U_l=U−D U_h. The parts are odd under negation, |U_l|<D, and there is no zero high bin. Use
```
V+Q U_l + s[Z*+B(U_h+H·sign U_h)],   H=16(1+ceil(p/D)).
```
The lowest digit has magnitude ≤p/2+Q(D−1)≤s/64, and Q separates its two coordinates as before. The sign lift separates from U_h in each triple equality. Opposite sites occupy opposite physical half-blocks, with a central macroscopic separation. The top bins have physical width comparable to sp; each full noncentral bin has D≍s/p sites, except for the two possibly partial outer bins. The lower digits stay within less than half a top-bin width, so sites cannot be reordered by more than one bin. In both layouts, after the early half is exhausted at least (p−1)/2 sites have already occurred; the central gap therefore does not diminish the required counts.

Translate the entire block so its first possible site lies near twice its top-bin width H₀, imposing translation residue close to s/5 modulo s. Here H₀≍max(p²,sp), and shifts of at most s accommodate the residue condition. The lowest digit in both layouts is within s/64 of zero. With the preceding maximum T<s/100, the ranges modulo s for sums of up to three terms involving different numbers of new sites are disjoint, centered at distinct multiples of s/5 with total error <s/16. This preserves B₃ even with the early front, and the same tag separates the old/new pair counts in comparisons at the tested multiples of s. Thus the exact prefix profile in the earlier proof survives; an old displacement has magnitude <min(s,p)/4, and the band exclusion for a single new site still holds.

Set θ=min(α,1), choose p≡3 mod 4 comparable to a sufficiently large fixed constant times T^(1/θ), and set s=floor(p^α). Such a prime exists for every large T by the prime number theorem for the fixed modulus four. Each preceding stage ends at a critical-size endpoint ≍T with population ≍T^(1/3), since it contains a native full block of the preceding prime and all triple sums are distinct. A required maximality gadget increases the preceding endpoint by at most a fixed factor. Indeed for the next small x, choose the new anchor greater than a sufficiently large constant multiple of the old maximum and then place its companion pair at a sufficiently large constant multiple of that anchor. The algebraic exclusions have bounded coefficients as in *SharpMaximalHostDensity.md*; take the constants larger than those coefficient bounds. Finitely many initial small x or endpoints can be absorbed into initialization. The gadget has only three sites. Thus before the present jump the population is comparable to p^(θ/3), and the new endpoint is again comparable to p³ with population comparable to p.

For X above a sufficiently large constant times H₀ and before completion of the early half the complete bins yield ≫X/p² sites. Indeed their width gives this directly when s≤64p, and otherwise each completed bin of width ≍sp carries ≍s/p sites. The entire retained early half suffices at and after the central gap. The old population covers all X up to a fixed multiple of H₀. Write γ=max(2,1+α). The crossover of p^(θ/3) and X/p² is p^(2+θ/3), and the initial front delay is comparable to p^γ. Thus all scales have count ≫X^β, where
```
β=θ / [3 max(γ,2+θ/3)].
```
This simplifies to the displayed cases. For sharpness of this achieved lower exponent, if γ≥2+θ/3 take X just before the new front, with only O(p^(θ/3)) sites. If γ≤2+θ/3 take X comparable to p^(2+θ/3). The number of new sites is O(X/p²+max(1,s/p)); the partial-bin error is O(p^(θ/3)) in this case. Both choices give the reverse logarithmic bound along infinitely many stages. The resulting sets have critical upper exponent 1/3 and the displayed strictly smaller lower exponent.

For the prime selection, see K. Kedlaya, *Notes on analytic number theory*, §4.4 (prime number theorem in arithmetic progressions), https://kskedlaya.org/ant/chap-primes-in-ap.html .
