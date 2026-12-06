# One-sided reconstruction and integer quantization of difference-set discrepancy

Let A and B be infinite ordinary B₃ sets of nonnegative integers, and write D⁺(A) for the positive differences between their vertices. Put a(H)=|A∩[0,H]| and e(H)=|(D⁺(A)∖D⁺(B))∩[1,H]|. Then exactly one of the following alternatives occurs.

* There is a unique integer translate C of B for which A∖C is finite. With k=|A∖C| one has e(H)=k a(H)+O(1).
* The ratio e(H)/a(H) tends to infinity.

Consequently its limit always exists in {0,1,2,…,∞}. A translate of B contains A exactly when liminf e(H)/a(H)<1, equivalently when sup_H(a(H)−e(H))=∞. In particular D⁺(A)⊆D⁺(B) implies translate containment of the original infinite rows.

The symmetric version recovers the exact number of vertex edits. If v=min_t |A△(B+t)| in the extended nonnegative integers, then
$$
 \frac{|(D^+(A)\mathbin\triangle D^+(B))\cap[1,H]|}{a(H)}\longrightarrow v.
$$
When v is finite the numerator is v·a(H)+O(1). Thus agreement outside finitely many positive gaps already forces equality of all gaps and equality of the rows up to translation. A single removed site shows the threshold 1 is sharp.

## The anchoring argument

Use signed nonzero D=C−C∖{0} for a B₃ row C. If two distinct directed gaps differ by the old shift p−q then they share a positive or a negative endpoint. For x,x+p−q in D their ordered pairs are exactly (q−z,p−z) or (z−p,z−q), with z∈C∖{p,q}. This is the direct three-sum cancellation in PrimitiveDifferencePatternGrowth.md. The equivalent positive triangle statement is Claim 1 of Girão et al., *Induced subgraphs of induced subgraphs of large chromatic number*, §3.1.

It follows that for distinct c,d∈C and x∉{c,d}, if both x−c and x−d are signed old gaps of C, either x∈C or c+d−x∈C. Indeed apply the two lists above to x−c,x−d, with old shift c−d. The two alternatives are mutually exclusive: if x and c+d−x were in C, their sum c+d would contradict the Sidon property. In particular a site x outside C has preserved absolute differences to at most **two** vertices of C. Three distinct c,d,e giving old differences to x would force c+d−x and c+e−x both in C. Their difference e−d already occurs from d,e. Uniqueness of nonzero directed gaps would force x=c. This argument applies with x on either side of, or between, the anchors.

For one-sided C, whenever n exceeds a constant depending on two fixed c,d and the lower bound of C, the reflected option c+d−n lies below C. Thus if both n−c and n−d are old positive differences, then n∈C. The lower-bound assumption on the infinite rows removes reflection from the reconstruction theorem.

## Proof of the quantization

If the ratio does not tend to infinity, take H_j→∞ with e(H_j)≤C₀a(H_j). For p∈A let m_p(H) be the number of n∈A, p<n≤H, for which n−p is missing from D⁺(B). Since A is Sidon, all the positive gaps counted over all p,n are distinct. Thus Σ_p m_p(H)≤e(H). By taking a diagonal subsequence, the ratios m_p(H_j)/a(H_j) converge to numbers d_p for every p in the countable row A. The finite partial sums prove Σ_p d_p≤C₀, so all but finitely many p have d_p<1/4.

Fix one such p. A positive fraction of the later vertices have n−p∈D⁺(B) along this subsequence. Choose among these a q>p with d_q<1/4. The gap q−p is shared, hence a translation C of B aligns its unique two representing endpoints with p,q. For all sufficiently large n∈A for which both gaps n−p,n−q are preserved, the anchoring argument places n in C. Therefore the overlap T=A∩C has
$$
 \liminf_j |T\cap[0,H_j]|/a(H_j)\ge 1-d_p-d_q>1/2 .
$$

Any site x∈A∖C has preserved differences to at most two sites of T. Given M distinct missing sites, pair all M with the common t∈T up to H_j exceeding the maximum of those M sites. These are distinct positive gaps of A, bounded by H_j. For each missing site at most two can be preserved, so
$$
 e(H_j)\ge M\,|T\cap[0,H_j]|-O_M(1).
$$
If the missing set were infinite, choosing arbitrarily large fixed M would contradict the bounded ratio. Thus only k sites are missing. Every positive gap of A with both endpoints in T belongs to D⁺(C)=D⁺(B). Gaps with two missing endpoints contribute at most binom(k,2). For a fixed missing x, the number of distinct positive gaps t−x≤H with t∈T and t>x equals a(H)+O_x(1), since translation of the endpoint cutoff by the fixed integer x changes any integer-set count by O_x(1), and only finitely many sites of A are missing from T. At most two such gaps are preserved, and each actual gap appears only once. Summing over the k choices yields e(H)=k a(H)+O(1).

If two different translates of B both contained A up to finitely many sites, their intersection would be infinite. Different translates of a Sidon set meet in at most one vertex, by uniqueness of a fixed nonzero difference. This proves uniqueness. Conversely, the finite-deletion computation applies whenever such a translate exists.

For symmetric discrepancies, boundedness along any subsequence of the total discrepancy divided by a(H) first gives A⊆C up to finitely many vertices. Therefore b(H)=|B∩[0,H]|≥a(H)−O(1), which bounds the reverse discrepancy divided by b(H) on the same subsequence. Apply the theorem in the reverse direction. The two translations must be inverse since a nontrivial translate of A meets A in at most one site. With finite symmetric difference the two vertex counts differ by O(1); adding the two directional gap estimates gives the assertion.

## Finite recovery with explicit error bounds

Let F have n≥16 sites and be ordinary B₃. Let B be any ordinary B₃ row and e=|D⁺(F)∖D⁺(B)|. If e≤n²/64, there is an integer translate of B or of −B meeting F in n−k vertices, with
$$
 k\le24e/n,\qquad k(n-k-2)\le e\le kn-\binom{k+1}{2}.
$$
Here e is the total number of missing pair distances of F, without any cutoff on B's witnessing vertices.

Form the graph on F joining sites whose gap is preserved. Since F is Sidon its complement has exactly e edges. At least 3n/4 vertices have missing degree ≤8e/n≤n/8 (when e=0 all vertices qualify). Greedily choose a triangle within these vertices. After two choices at least 3n/4−2−2n/8>0 candidates remain. A shared edge aligns the first two anchors with B; the third belongs either to this translate or its reflection through the sum of those two anchors. Choose the orientation containing all three. Any vertex preserving its edges to all three anchors also belongs to the aligned row, by the at-most-two rule. All unaligned sites therefore belong to the union of three missing neighborhoods and k≤24e/n. Among the k(n−k) pairs between aligned and unaligned sites, at most 2k are preserved. Every pair inside the aligned set is preserved. This gives both bounds on e.

The infinite theorem addresses the full, untruncated positive difference data. It does not assert that a cubically dense B₃ row exists or that the unrestricted counting liminf vanishes.
