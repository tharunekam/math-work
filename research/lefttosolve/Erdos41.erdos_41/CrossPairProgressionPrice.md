# Pair-sum progressions that force the Erdős 41 counting conclusion

Let A be any infinite B₃ set of positive integers. Suppose 2A contains arithmetic progressions of length L≥3 and positive integer stride s. For each one, and for every integer x≥0, one has the nonasymptotic bound
```
|A∩[x,x+(L−2)s)| ≤ s.
```
Indeed, two sites in this window congruent modulo s would differ by ks with 1≤k<L−2. The fixed-displacement adjacency theorem gives L≤k+2, a contradiction. There is at most one site in each residue class. No restrictions on the location of the progression, on repeated summands, or on which pairs represent it are necessary.

Consequently, whenever L/s² tends to infinity along any such family, the original Erdős 41 counting liminf for A equals zero. At N=(L−2)s−1 the counting numerator is at most s, giving
```
A(N)/N^(1/3) ≤ s / ((L−2)s−1)^(1/3).
```
The cubed right side tends to zero as s²/L tends to zero, and the windows grow without bound. Quantitatively, for the zero-based increasing enumeration a₀<a₁<⋯, one has a_s−a₀ ≥ (L−2)s. A putative globally cubic row with a_s≤D(s+1)³ can therefore never have L>2+D(s+1)³/s. Every row supplied by the all-stride construction with unbounded L/s² is covered, including its slowly growing stride choices and all power exponents α<1/2. Those examples have positive critical limsup and zero critical liminf in the same set.

For the matched progressions of *AllStrideAntipodalCrossPairs.md* the endpoint improves from (L−2)s to Ls: no difference ks with 1≤k<L may occur anywhere in the whole row. This follows from the disjoint matching representations and B₃ directly. The general statement above applies to arbitrary arithmetic progressions in 2A.

A related estimate holds without imposing progression structure. For any finite interval I of W consecutive integers and any X≥0, anchoring every pair sum in 2A∩I with every site of A∩[0,X] gives
```
|A∩[0,X]| · |2A∩I| ≤ 3(W+X).
```
Each three-sum has a unique three-term multiset, with at most three choices of distinguished anchor. If the chosen pair sums form a family with vertex-disjoint representing multisets, the factor 3 improves to 1: two distinct such pairs cannot occur as two submultisets of the same three terms even if one of the pairs repeats its own vertex. A sequence of such intervals with |2A∩I|/W^(2/3) tending to infinity also forces the original counting liminf to vanish. Neither sufficient criterion presumes that all B₃ rows have the required local concentration.
