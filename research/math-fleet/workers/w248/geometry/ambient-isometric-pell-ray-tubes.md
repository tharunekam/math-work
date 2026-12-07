# Ambient isometric ray tubes past the first far translations

For all n>2 use the four registered signed marks of Γ=SL₂(ℤ) and G(n)=SL₂(ℤ/n). Let πₙ denote actual reduction. For integers K,L≥0 consider the subset of the integral group

    V(K,L)={Tᵗ a:0≤t≤K, |a|Γ≤L}.

All distances on this set are the ambient group distances, allowing paths through arbitrary vertices.

1. At any modulus n, if 20α^(K+4L+1)+2<n² and 2K+4L<n, reduction is an isometric embedding of V(K,L) for the true original signed metrics. Between every pair of these vertices it also preserves the full set of labeled shortest strings.
2. On the arbitrarily high-dimensional families of d53a071808d56a212321484099e356c4595020b3, for every η>0 there is c>0 such that the same conclusion holds simultaneously on every modulus in the block for all but Oη(J^η) indices J≤j≤2J, with

       K=floor(16j+c√log j),       L=floor(c√log j).

   This extends the isometric tube *past* the scale at which other far exponents on those same marked translation circles are already reached by a shortcut. The exact integral word-count preservation applies to all pairs throughout the tube, not only to the centerline. Left translates give the corresponding isometric neighborhoods along any marked left coset of the translation subgroup.

## The near-competitor condition

A sufficient condition for the tube is that there be no nontriangular integral matrix W with W≡Tˢ mod n and projective length ≤|s|+4L for any integer |s|≤K. At unrestricted n the first size condition supplies this by the uniform translation bound 7cfe50fb0a9c5f1d220ff6ce4694407abf0d5db7. For a nontriangular matrix its signed and projective lengths agree because any representing projective word has a rotation and both integral sign lifts can be supplied.

On the many-gap levels, the hyperplane proof at ec469ada6199165d6902744c87956fc919b5609f and d53a071808d56a212321484099e356c4595020b3 allows the enlarged additive slack. Put K≤16j+h, 4L≤4h. Any indicated competitor has projective length at most 16j+5h. The unconditional norm lower bound forces |s|≥16j−O(1)−4h. The defect therefore remains O(h+1); the full sparse-fold estimate gives at most exp(O_m((h+1)²+(h+1)log log J)) possible values of s for all block parameters throughout the dyadic interval. The revised lower and upper bounds on |s| again allow only O(h+1) total indices per s. Choosing c small depending on the fixed gap box, m and η proves the sufficient condition simultaneously. Here 2K+4L<n automatically at large j.

## Distances and actual words

For two integral tube vertices the difference is X=a⁻¹Tˢb with |s|≤K and |a|,|b|≤L. Take any finite word representing πₙ(X) of length at most |X|Γ, and let X′ be its actual signed integral product. It satisfies

    V=aX′b⁻¹≡Tˢ mod n,      |V|Γ≤|s|+2(|a|+|b|)≤|s|+4L.

The sufficient condition forces V to be upper triangular over the integers. Its two integral diagonal signs are positive since it reduces to a positive unipotent and n>2. Thus V=Tʳ with |r|≤|s|+4L. Because 2K+4L<n, its congruence r≡s forces integer equality r=s, and X′=X. Integral shortest words map to finite words of the same length, and every finite word no longer than that minimum spells exactly the same integral X. Therefore distances and the complete labeled geodesic sets agree. The equality of ambient distances also gives injectivity of the subset itself, independently of repeated parameterizations of its points.

In particular any fixed block choice with the reciprocal cusp progressions of 02604a3039046404a149cfe0d4ecf9b90c90c378 can have growing sets of far exponents reached by radius K while a long, growing-width neighborhood of the consecutive integral translates is still isometric. These conclusions concern exact subspaces of the original graph; full all-radii sphere unimodality remains unsettled.
