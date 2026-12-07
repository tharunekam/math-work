# R2.H1: a direct low-weight localization argument for singular support

Paper proof and staged abstract Lean candidate, native pending. This is an alternative implementation target for the known pure-image theorem, not a new proof of the Hodge conjecture. It refines the earlier relative and ambient obstruction notes without assuming joint-kernel vanishing, and avoids a separate theorem identifying the whole lowest-weight piece with a resolution image.

Let m=2k>0. Work with rational homology, using the convention that H_m of a smooth projective variety is pure of weight -m. Let Y be a closed projective support of dimension <= k+1 inside the smooth projective X. Take p: Ytilde -> Y from a disjoint union of projective resolutions of the irreducible components. Choose a closed S of dimension <= k containing the singular loci of the top-dimensional components, their pairwise intersections, and all components of dimension <= k. Enlarge S, if necessary, by the proper closed exceptional image in each top-dimensional component. Then p is an isomorphism over U=Y minus S; put E=p^{-1}(S). If Y is empty or entirely of dimension <= k, no reduction is needed. For k=0 handle H_0 separately.

## Common Borel-Moore target

Since Y, Ytilde, S and E are proper, their Borel-Moore homology agrees with ordinary homology. The two localization sequences, with the same open target via p, give

    H_m(E) -> H_m(Ytilde) --q--> H_m^BM(U) --d--> H_(m-1)(E)
      |             |p_*             ||                     |
    H_m(S) -> H_m(Y)      --r--> H_m^BM(U) --b--> H_(m-1)(S).

Proper pushforward commutes with open restriction and the connecting maps. The arrows are morphisms of rational mixed Hodge structures (MHS); no Tate twist is inserted into the localization boundary. Let f=p_*, i the inclusion from S, j the inclusion from Y to X, and o=d r. Exactness of the top and bottom rows gives

    ker(o) = im(f) + im(i).

Indeed, for o(z)=0 choose x with q(x)=r(z). By naturality r(f(x))=q(x); thus r(z-f(x))=0 and exactness gives z=f(x)+i(s). Conversely d q=0 and r i=0. This route uses common open-complement Borel-Moore localization rather than a relative quotient homeomorphism plus PL good-pair comparison.

## Use strictness only for the ambient map

The proper variety E has H^(m-1)(E;Q) of weights in [0,m-1]. Duality of finite-dimensional rational (co)homology therefore gives H_(m-1)(E;Q) of weights in [1-m,0]; in particular W_(-m) H_(m-1)(E)=0. The obstruction o preserves weights. Consequently every z in W_(-m) H_m(Y) satisfies o(z)=0.

Since H_m(X) is pure of weight -m and j is strict for weights, any y in H_m(Y) has z in W_(-m) H_m(Y) with j(z)=j(y). Apply the preceding kernel identity to z:

    j(y) = j(f(x)) + j(i(s)).

This proves the required ambient image equality on paper under the ordinary MHS localization facts. It does not assert that o(y)=0 or that H_m(Y) itself splits. In terms of the previous ambient obstruction note it proves o(ker j)=im o by taking y-z, without separately constructing or auditing an MHS on the obstruction quotient. No application of the general Weber pure-image theorem is needed in this derivation.

## Make the residual S term a pure source

Because dim_C S <= k, choose a dense smooth open V of its k-dimensional components, disjoint from lower-dimensional components and component intersections; the closed remainder T has complex dimension <= k-1. The Borel-Moore groups in degrees 2k and 2k-1 of T vanish by the real dimension bound, so H_(2k)(S) -> H_(2k)^BM(V) is an isomorphism. The latter has one orientation generator for each connected component of V. Smooth proper resolutions of the k-dimensional components of S, chosen isomorphic over V, carry these generators to S by proper pushforward and localization naturality. Hence the map from their direct sum of top homology groups onto H_(2k)(S) is surjective. This also handles S of strictly smaller dimension, for which H_(2k)(S)=0. The same reasoning applies if S is disconnected or empty.

Combine the smooth resolutions of Y with these smooth resolutions of S. Their H_m groups form a polarizable pure rational Hodge structure of weight -m. The map to H_m(X) has image equal to im j, by the preceding two arguments. Its image is a pure sub-Hodge structure. Semisimplicity of polarizable pure rational Hodge structures splits the kernel, so a rational class of type (-k,-k) in im j has a lift of that type. Each resolved component of dimension <= k can be retained entirely; on components of dimension k+1 the lift is Poincare dual to a degree-two (1,1) class. The earlier Chern-trivialization support lemma then gives dimension <= k, subject to the still-needed formal comparison and Chern realization. Proper pushforward and finite union preserve this dimension bound.

## Implementation boundary

The staged declaration `W863WeightLocalization.ambient_split_of_weight_cut` encodes the exact low-weight step with explicit predicates and strictness, preservation, zero-level and kernel hypotheses. It is an abstract additive-group lemma, not a geometric implementation. It has no native verdict and adds zero verified theorems. The existing relative-support source remains untouched.

Required formal inputs: actual Borel-Moore/singular chain comparison on proper registered schemes; localization and proper-map naturality; MHS structures and weight bounds on the registered groups and strictness of j; top-degree Borel-Moore dimension vanishing and fundamental classes; pure rational splitting; period comparison and Chern-trivialization supported duality. In particular this does not remove the need for mixed Hodge theory, and the dependencies may be larger than using the existing Weber route if a pure-image theorem is available. The construction is an alternative to the existing conditional route, not a measured dependency improvement.

References for classical inputs: A. Weber, *Pure homology of algebraic varieties*, https://arxiv.org/abs/math/0302340 (existing route); Deligne's proper cohomology weight bound as stated in Theorem 1.6 of https://www.bourbaki.fr/TEXTES/Exp1213-Hoskins.pdf ; compatibility of Borel-Moore localization with weights, e.g. Lemma 4.9 and its proof in https://doi.org/10.1007/s00029-020-00553-x (that article uses opposite homological weight signs). These are mathematical references, not Lean axioms or verification receipts.

The ordinary-support assembly and queued source-bound checkers are unchanged.
