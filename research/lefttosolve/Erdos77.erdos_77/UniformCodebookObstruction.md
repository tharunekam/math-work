# Uniform codebook obstruction to nonadaptive far-row replacement

2026-12-04. Written mathematical proof; the new finite support-union lemma is an unverified Lean draft until the hosted check completes. This advances the open far-row direction in SparseEditCertificate.md, rather than repeating the deleted-anchor-only bound.

Let C be a maximum-order (k,k)-avoider, k >= 3, N=R(k,k)-1. Write V for its vertex set. Let P be a fixed family of Q arbitrary red/blue row centers (functions V -> {red,blue}), chosen before the deletion set E. They need not be patterns of vertices of C, and can be far from all such patterns. For d >= 0 write

    B=(k-1) k^d,    A=2b(b+1)^(2d), b=2(k-1).

## 1. Uniform obstruction for genuinely new centers

For each center p, consider the graph on V plus one new vertex whose row is p flipped on S, for each subset S of V. By exact Ramsey maximality every such graph has a monochromatic K_k; it includes the new vertex. Choose a witness for each S; its old-vertex support W_p(S) has exactly k-1 elements. Use the bounded witness-guided tree of SparseEditCertificate.md at depth d and branching k-1. This produces H_p of size <= B (union of supports). If E misses H_p, no vertex in any (k,k)-avoiding extension of C[V\\E] may have a row at Hamming distance <= d from p restricted to V\\E: encode the final flips as F subset V\\E, |F|<=d, and choose a node S subset F whose W_p(S) is disjoint from F\\S. The witness survives deletion and its edge colors are unchanged in the final assignment. Contradiction.

The union H = union_(p in P) H_p has size <= QB. Thus for any h with QB+h<=N there exists an h-deletion E for which **all** Q Hamming balls are forbidden simultaneously in every avoiding extension. The argument allows arbitrary correlated new rows and arbitrary new-new edge colors. It applies to predetermined far centers, not to a center chosen after seeing E. No independence assumptions are used.

## 2. Simultaneous exact rigidity of the old-anchor and codebook components

Use the per-anchor two-row certificates H_v from SparseEditCertificate.md (35), |H_v|<=A, H_v subset V\\{v}. Set M=V\\H. On M connect distinct u,v if u in H_v or v in H_u. There are at most |M| A edges, since each v contributes at most A outgoing incidences within M. The elementary ordering argument gives an independent set of size at least |M|/(2A+1): keep vertices preceding all their neighbors; sum the probabilities 1/(deg(v)+1) and apply Cauchy-Schwarz. If

    Q B + h(2A+1) <= N,                                      (39)

then |M|>=h(2A+1), so choose an h-subset E of that independent set. Every anchor v in E is good (E misses H_v), and every predetermined center p is forbidden (E misses H_p). In any avoiding extension, assign each row within d of a deleted anchor to one such anchor. The two-row certificate implies this assignment is injective, hence at most h such rows. Every row near the predetermined codebook is impossible. In particular, any replacement using only these two types of patterns cannot have more than h rows; if it has h, its anchor assignment is a bijection and no row is within d of any predetermined center.

This result is a structural restriction on proposed row constructions for actual extremizers. The impossibility of a larger graph itself was already known from maximality; the new information is the simultaneous restriction of individual row types and the explicit codebook-size threshold.

## 3. Separated-scale exponent

Along the full-scale limsup subsequence, put L=limsup log2 R(k,k)/k >= 1/2, h=R(ceil(.95k),ceil(.95k))-1 and d=floor(k/(200 log2 k)). Then log2 B <= .005 k+o(k), log2 A <= .01 k+o(k), h<=2^((.95L+o(1))k), and N=2^((L+o(1))k). Hence h(2A+1)=o(N). For all sufficiently large k in this subsequence, take any predetermined codebook of size Q<=floor(N/(2B)); (39) holds. Its admissible maximum size Q_max=floor(N/(2B)) satisfies

    Q_max/h >= 2^((.05 L-.005-o(1))k) >= 2^((.02-o(1))k).

Thus even a codebook exponentially larger than the entire deleted block can be simultaneously excluded while retaining exact deleted-anchor injectivity. This is substantially different from excluding a fixed finite number of far centers by a random-deletion union bound. The center family must be fixed before E is selected. It does not imply a bound on adaptive codebooks; a method that uses the whole deletion set to generate new far rows is not covered.

## 4. Exact remaining gap

Neither (39) nor the earlier typical-deletion barrier gives an unconditional separated-scale growth relation. The next genuinely different direction is deletion-adaptive pattern generation; identify a quantitative bound on the number of possible lifted centers over deletions, or exploit certificate-intersecting deletions rather than only good ones. Do not claim the above excludes arbitrary far rows. There is no independent value or convergence proof for the parent.

## Lean scope

The revised SparseEditCertificate draft repairs the actual compiler diagnostic "not a positivity goal" by deriving strict positivity before using omega to obtain the natural-number inequality. The new family_support_certificate combines the bounded support certificates over a finite predetermined family using the checked finite union cardinal bound. The graph-level instantiation and ordering argument are written mathematics, not yet kernel verified. The existing pinned helper workflow now expects five audits in this module. Earlier run 47375768180 failed with two dependent sorryAx audits; its actual compiler report is preserved separately. No upstream publication or full-target official check.
