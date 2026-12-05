# Distinct submasks have distinct nonreciprocal factors

Worker w34, 2026-12-05 UTC. Let A be a finite integer B3 set. Each subset U with |U|≥3 has an endpoint-normalized polynomial P_U(X)=Σ_{u∈U} X^{u−min U}. The preceding mask theorem gives P_U=R_U F_U with R_U self-reciprocal and the unique remaining monic irreducible F_U non-self-reciprocal. Then

    U ≠ V, |U|,|V| ≥ 3   ⇒   F_U ≠ F_V.                               (1)

This holds for overlapping subsets too. Its proof uses the sign roles in the B3 condition, which allow repeated positive entries.

## Reflection of cross differences

Suppose sets U,V⊂A, each of size at least three, have U−V=t−(U−V). For any x∈U and y∈V there are x'∈U,y'∈V with x+x'−y−y'=t. If x−t is outside V, each representation y+y'−x'=x−t has its negative label x' distinct from both positive labels, since otherwise its value is in V. Under B3 any two such representations have the same negative label and the same unordered positive pair. Indeed moving their negative labels across the equality gives an equality of triple multisets; the distinguished negative label must match the other negative label, and the residual pair agrees up to swap. Thus there can be at most two distinct choices for y, contradicting |V|≥3. We obtain U⊆t+V. Interchanging the two sets and replacing t by −t gives V⊆−t+U, hence U=t+V. A nonzero t would then be the difference of two distinct ordered pairs in A, violating B2. It follows that t=0 and U=V.

One finite stability statement behind this argument is worth noting. If U,V are any subsets, then the number of ordered (x,y)∈U×V admitting a reflected representation is at most |V| h + 2(|U|−h), where h=|U∩(t+V)|. Indeed every x outside the intersection contributes at most two y. For t≠0 one has h≤1 by B2. The transposed bound holds as well.

If F_U=F_V, then the products P_U P_V* and P_U* P_V coincide, both being R_U R_V F_U F_U*. The first support is (U−min U)+(max V−V), while the second is (max U−U)+(V−min V). Their equality says that U−V is invariant under reflection with parameter t=(min U+max U)−(min V+max V). Applying the preceding result proves (1). In particular the 2^m−1−m−binomial(m,2) submasks of cardinality at least three in an m-label array yield that many pairwise distinct irreducible factors. This is a structural assertion; it supplies no leading packing bound.

## Compressed residue classes and dilations inside the factor

Fix k≥2 and residues 0≤i<k with nonempty A_i={a∈A:a≡i mod k}. Put C_i={(a−i)/k : a∈A_i}. Each C_i is an integer B3 set. Two distinct nonempty C_i,C_j cannot have a common non-self-reciprocal irreducible factor in their masks. Such a factor would force both cardinalities to be at least three: one- and two-label masks have no non-self-reciprocal factors. Each would then have the same unique nonreciprocal factor after normalizing the endpoints, so C_i−C_j would admit a reflection parameter t. Scaling and restoring the residue offsets gives

    A_i−A_j = [kt+2(i−j)] − (A_i−A_j).

But A_i and A_j are disjoint subsets of the same B3 set, and the reflection lemma just proved would give A_i=A_j. This contradiction proves the claim.

Now normalize min A=0 and suppose F_A(X)=G(X^k) for k≥2 and G∈Q[X]. Then G is an irreducible non-self-reciprocal polynomial with constant coefficient 1: reducibility or self-reciprocity persists under substitution. Write R_A(X)=Σ_{j=0}^{k−1}X^j H_j(X^k). Comparing the coefficients in P_A=R_A F_A shows that the raw class polynomial Σ_{c∈C_j} X^c equals G(X)H_j(X) in every nonempty class. Since G has nonzero constant term, it also divides the endpoint-normalized class mask. The preceding impossibility allows only one class, and it is zero since 0∈A. Conversely, if all a∈A are divisible by k, set A'=A/k. Substitution in P_{A'}=R_{A'}F_{A'} shows the unique irreducible nonreciprocal factor of P_A is F_{A'}(X^k), by the all-dilations theorem in RESEARCH_IRREDUCIBLE_MASK_FACTOR.md. Thus for every k≥2,

    F_A belongs to Q[X^k]   if and only if   k divides every a∈A.

In particular for a primitive mask the dominant irreducible factor is both irreducible under all positive dilations and is not itself a proper power substitution. No assertion about pairwise ratios of arbitrary Galois conjugates is required.
