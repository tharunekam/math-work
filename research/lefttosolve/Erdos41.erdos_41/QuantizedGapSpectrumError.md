# Quantization of the error between two positive gap spectra

Let A,B be infinite ordinary B₃ sets of natural numbers. Write P(R)=|A∩[0,R]| and D_A,D_B for their full positive site-difference sets, including gaps from sites above R. Define

    M(R)=|(D_A∖D_B)∩[1,R]|.

The limit of M(R)/P(R) always exists in {0,1,2,…,∞}. The finite value k occurs precisely when a unique integer t satisfies |A∖(B+t)|=k. In that case M(R)=kP(R)+O_{A,B}(1) for every R. In particular even boundedness of the normalized discrepancy on just one unbounded subsequence forces a global finite-defect containment, and liminf M(R)/P(R)<1 forces exact containment. This applies to sequences of arbitrarily irregular growth.

There is a symmetric edit distance version. Put S(R)=|(D_A△D_B)∩[1,R]|, and let L(R) be any positive normalization between the smaller and larger of P_A(R),P_B(R) for sufficiently large R. Then S(R)/L(R) tends to an integer or infinity. The finite integer is exactly |A△(B+t)| for the unique finite-error alignment. At finite distance, S(R)=|A△(B+t)|L(R)+O(1). Translations themselves cost zero.

## Recovering a template along a sparse sequence of cutoffs

In the gap graph of B on the n=P(R) sites A∩[0,R], each missing edge uses a distinct old A-gap by B₂, and its length is at most R. Write m for the number of missing edges, so m≤M(R). If m=o(n²), delete the vertices with more than √(2m) missing incidences. At most √(2m) sites are lost, by summing missing degrees (when m=0 delete none). The resulting n−o(n) sites have minimum degree at least n'−1−√(2m) for n' remaining sites. By the finite majority theorem of *FiniteGapMajorityCycles.md* they lie in one signed translate of B. Call the full intersection of this template with the prefix S, with s=|S|≥n−o(n). Every one of the n−s outsiders misses at least s−2 incidences into S, so

    (n−s)(s−2) ≤ m.

If M(R)≤Cn on any sequence R→∞, all its sufficiently large prefixes thus have n−s≤2C+1. The recovered templates must eventually coincide: fix more than 2(2C+1)+2 initial A-sites. Two of the templates covering all but 2C+1 of these anchors must share three anchors, whereas distinct signed templates of an infinite B₃ set intersect in at most two sites. Templates of the opposite sign are bounded above, and therefore cannot cover n−O(1) unbounded natural sites. Thus a single positive template B+t contains all but some finite set E⊂A. The same finite-intersection argument gives uniqueness. If no finite-error alignment exists, boundedness on every possible subsequence has been ruled out, proving divergence to infinity.

## Counting the finite defects

Let S=A∩(B+t) and E=A∖S, |E|=k. Every gap between S-sites is in D_B. For a fixed a∈E, all but at most two gaps from a to S are outside D_B by the outsider lemma. All such gaps are distinct across all choices of a and its S partner by B₂ of A. There are P(R)+O_a(1)+O(k) partners s∈S with 0<|s−a|≤R, since |P(R+a)−P(R)|≤a and the lower tail eventually vanishes. Finally there are at most binom(k,2) gaps between E-sites. This proves M(R)=kP(R)+O(1).

If S(R)≤C L(R) along a subsequence, pass to a subsequence where one sequence, say A, has the larger counting function. Then M(R)≤C P_A(R) there, giving a finite-error alignment A⊆B+t up to finitely many sites. This implies P_A≤P_B+O(1) everywhere, so on the same subsequence P_B and L differ by O(1). The reverse one-sided theorem gives B⊆A+u up to finitely many sites. Composing yields infinitely many sites in A∩(A+t+u), which by B₂ forces u=−t. Hence the two normalized counts differ by O(1) everywhere and the two one-sided asymptotics add to the asserted symmetric formula.

## Subquadratic one-sided errors at every scale

If M(R)=o(P(R)²), evaluating the preceding deletion argument at each consecutive A-site gives a template containing 1−o(1) of every initial rank prefix. Templates on successive prefixes overlap in more than two sites, so they are eventually constant, and again have positive sign. For that unique t the unmatched sites E(R) in A∩[0,R] satisfy

    E(R)(P(R)−E(R)−2) ≤ M(R),        E(R)=o(P(R)).

For the prefix-only missing-edge count m(R), the corresponding upper bound is m(R)≤E(R)(P(R)−E(R))+binom(E(R),2). Thus even if the full gap error is inflated by very late A-pairs, the prefix-only discrepancy recovers the actual number of exceptional sites to relative o(1) through m(R)/P(R) whenever E(R)>0.

For two positive-critical rows with P_A(R),P_B(R) bounded below by cR^(1/3) eventually, a symmetric spectral discrepancy o(R^(2/3)) therefore gives translations carrying 1−o(1) of either set into the other. The two shifts are reciprocal. Indeed each row has P(R)=O(R^(1/3)) by B₃ triple packing, so the counts are comparable, and the composed alignments retain 1−o(1) of A in both A and its composite shift. Consequently |P_A(R)−P_B(R)|=o(R^(1/3)) and the normalized counting liminfs coincide. The unrestricted root assertion that all such liminfs vanish remains open.
