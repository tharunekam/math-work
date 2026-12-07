# A random sparse chart determines its possible target fields

Retain a Bernoulli-θ subset S⊂E=F_(p^r), where s≥2 is fixed, p>2s, and

    θ ≥ C_s (log |E|) |E|^(−(s+1)/((2s+1)(4s+3))).

With probability tending to one, simultaneously for every finite target field K and every h≥2, each one-way Freiman-(s+1) map Γ_s(S)→Γ_h(K) extends uniquely to a one-way Freiman-(s+1) map of the full source chart into the target chart. In different characteristic it is constant. In the same characteristic, apart from constants it has exactly the form

    T(u)=c+P(u^(p^i)),   E⊂K,   P∈K[X],   deg P≤⌊s/h⌋

on S, as in [the full classification](ClassifyingMomentEmbeddings.md). Furthermore if the original map reflects as well as preserves length-(s+1) equalities on S, its extension is an embedding of the full chart. Thus genuine embeddings exist exactly when E⊂K, h divides s and [K:E]≥s/h. The random event is independent of the target's degree and of h.

## Lifting the graph constraint to the full field

[The sparse integral group theorem](RandomMomentBalancedFibres.md) first extends maps uniquely to the full chart into the ambient abelian group K^h. This alone does not ensure the new values lie on the target curve. Different characteristics force the linear part zero immediately. In characteristic p, consider the E-linear function space W spanned by the constant, the pure monomials u^(j p^i) with 1≤j≤2s and 0≤i<r, and the products u^(a p^i+b p^j) with i≠j and 1≤a,b≤s. Its dimension is O_s(r²). Each reduced polynomial there has ordinary degree at most 2s p^(r−1)<|E|. Evaluation on a random O_s(r²+log |E|) sample is injective on W with high probability, even after extension of scalars to an arbitrary field containing E. Indeed, while the evaluation vectors span a proper subspace there is a nonzero polynomial orthogonal to them; at least 1−2s/p≥1/(2s+1) of all sites increase the rank. Sampling without replacement only improves that probability because earlier sites cannot increase rank. Binomial domination and the standard lower-tail bound give the claim. The much larger Bernoulli S contains a uniform sample of that size with high probability. Full column rank over E persists over its algebraic closure, so one sample suffices independently of all coefficient fields.

Write F_j for the j-th ambient extension and T=F₁. All F_j are constant plus pure powers up to s by the full chart group. The polynomial T²−F₂ belongs to W and vanishes on S, hence on E. The full-field mixed-digit argument gives T=c+P(u^(p^i)) and E⊂K for nonconstant T. If any j≤h first had j deg P>s then j deg P≤2s, so T^j−F_j would again lie in W, vanish on S and vanish everywhere, contradicting its largest digit. Otherwise T^j−F_j belongs to W for every j≤h and also vanishes identically. This proves actual extension within the target chart.

## Testing the ambient kernel on sampled tuples

For any nonzero v∈E^s, there are ≳_s |E|^(s+2) squarefree 2(s+1)-tuples realizing v as a difference of (s+1)-sums, uniformly for |E| sufficiently large. The main term and uniform Weil error are in [the embedding proof](ClassifyingMomentEmbeddings.md). Removing tuples with shared or repeated sites costs O_s(|E|^(s+1)): after cancelling common sites, the nonzero multiplicity equations with prescribed right hand side have at most O_s(|E|^max(b−s,0)) solutions in b distinct active sites by the Vandermonde Jacobian, even at nonzero v. If t additional distinct sites cancel out, then b+2t≤2s+2. In the case t=0 with a repeat one has b<2s+2, and if b<s then t≤s because v≠0. These bounds give the claimed error. A single site belongs to at most O_s(|E|^(s+1)) such squarefree supports by the same Jacobian calculation.

Greedy disjoint packing supplies ≳_s |E| pairwise vertex-disjoint witnesses for each nonzero v. The chance S contains none is ≤exp(−c_s |E| θ^(2s+2)). A union bound over |E|^s vectors tends to zero under the stated θ assumption. Every nonzero vector in the ambient source is therefore detected by an actual pair of sums on S. Reflection on S forces the extended linear part to have zero kernel, as required.

The same arguments show deterministic stability after at most c_s |E| arbitrary erasures for some c_s>0. Use [the deterministic completion bound](PuncturedMomentFreimanGroup.md) for the group, the ordinary polynomial root bound for W (retain more than 2s|E|/p sites), and the disjoint witnesses for each nonzero v. In particular, equal-order nonconstant embeddings between such large charts force subfield inclusion and semilinear affine parameters. A strictly increasing tower of full equal-order charts with these embeddings has successive cardinalities at least squared, since the characteristic is fixed and every proper field extension has degree at least two.
