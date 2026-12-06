# Schur homomorphisms of positive gap sets

For a row A write D(A) for its set of positive differences. A Schur homomorphism f:D(A)→D(B) satisfies f(x+y)=f(x)+f(y) whenever x,y,x+y all belong to D(A). It need not initially be injective, order preserving, surjective, or required to reflect sums. Suppose the target B is ordinary B₃.

* For a finite source of at least three vertices, every such map is induced by a unique order-preserving or order-reversing vertex embedding A→B. It sends each positive gap to the absolute difference of its two image endpoints.
* For infinite one-sided integer rows the embedding is necessarily increasing.
* In either case the source is itself B₃, the gap map is injective, and it reflects every Schur triple. Conversely, between B₃ rows, every monotone or antitone vertex embedding produces a Schur homomorphism.

For n,m≥3 finite B₃ rows the exact number of positive-gap Schur homomorphisms is 2 binom(m,n), interpreted as zero for n>m. In particular the abstract Schur structures of all n-site B₃ rows are isomorphic, with exactly two automorphisms. The abstract structure of any one-sided infinite B₃ row has only the identity automorphism. This describes the limitation of pure positive-gap incidence data for the critical-density question: the semigroup of recorded additions, without the actual numerical lengths, is identical for every one-sided infinite B₃ set.

## Constructing the vertex map

Translate the source to least element zero. Set f(0)=0 and write c(x)=f(x) at its positive vertices. For x<y in A, one has c(y)−c(x)=f(y−x)>0 by the Schur relation x+(y−x)=y when x>0, and by normalization when x=0. Therefore c strictly increases on the source. Every positive difference of the transformed vertex row C=c(A) belongs to D(B).

For finite A with largest vertex T, choose a target arc [b,b+c(T)] realizing the full transformed span. It is unique because B₃ implies Sidon. Select one interior vertex p. Its transformed distances to the two endpoints give two gaps of B summing to c(T). The target path condition places either b+c(p) or b+c(T)−c(p) in B. The two cannot both occur, because the two reflected middle points would sum to the sum of the fixed endpoints, violating Sidon (this works also if they coincide). Three selected target anchors now fix the direction: every additional c(x) has all its signed distances to these three anchors in B−B in the selected alignment. The three-anchor reconstruction lemma puts the aligned point in B. Accordingly the image embedding is either b+c(x) or b+c(T)−c(x). Its full-span target arc and one interior site establish uniqueness. With only two source sites the two orientations describe the same one-gap map, so that case has binom(m,2) maps.

For an unbounded source, C is unbounded by strict increase. The one-sided gap inclusion theorem implies C+b⊆B for some b, so the image embedding increases. Its first two points determine b by uniqueness of a positive target gap.

Each target gap determines its unique two endpoints. As different source arcs have distinct endpoint images, equal source gaps are impossible unless the arcs coincide. Moreover if three positive source gaps satisfy x+y=z, their images are target intervals which must concatenate. Pulling the common endpoints back proves the source path condition; GapPathOnly.iff_paths proves source B₃. Conversely, if f(x)+f(y)=f(z) for any three source labels, the target intervals concatenate again, forcing exactly x+y=z in the source. Finally every order embedding of one B₃ row in another acts on interval labels, and every source addition comes from an actual cut of an interval. These assignments respect all additions. In the finite case each chosen target n-subset permits both orientations independently, giving the stated enumeration.

The finite alignment and the construction of bounded and unbounded embeddings are formalized in FiniteGapAlignment.lean and GapSchurMaps.lean. A direct enumeration validator tests source rows without assuming their gaps are unique or that proposed maps are injective.
