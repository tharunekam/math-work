# An arbitrary fixed B₃ prefix yields an equivalent cubic-deadline problem

Let d_k be the minimum of max_{1≤i≤k} a_i/i³ over increasing k-term rows of natural numbers with unique unordered triple sums, repetitions allowed. Subtracting the first term allows a₁=0. Fix a normalized B₃ prefix P=(p₁,...,p_m), where m≥1, p₁=0 and M=p_m. Put c_P=max p_i/i³. Let d_{m+n}(P) be the same minimum for rows starting with precisely P. Appending a new point larger than three times the preceding maximum always preserves B₃. Each set of candidate rows below a fixed ceiling is finite. These two facts ensure that all the stated minima exist.

For every n≥2,
\[
 d_{m+n}\le d_{m+n}(P)\le \max\{c_P,(4M+3)d_n\}.                 \tag{1}
\]

Consequently d_k tends to infinity if and only if the rooted optima d_k(P) tend to infinity, for any one fixed P. In particular, a rooted lower bound H>c_P at depth m+n yields the unrestricted lower bound d_n≥H/(4M+3).

## Embedding the tree of tails

Let T=(t₁,...,t_n) be any normalized B₃ row. Set L=4M+3 and s=2M+1. For m≥2 take r=s+L. For m=1, one has M=0 and we take r=1. Append to P the following increasing list:
\[
                  r+L t_1,\ldots,r+L t_n .
\]

An equality involving a triple entirely of old points must use exclusively old points on both sides, because r>3M. Otherwise both triples contain at least one tail term. Reduce the equality modulo L and subtract the mandatory residue s from each side. The remaining unordered template pair has sum in one of three disjoint integer ranges,
\[
       2P\subset[0,2M],\qquad s+P\subset[2M+1,3M+1],\qquad
       \{2s\}=\{4M+2\}.
\]
All lie below L. Within the first range pair sums are unique, since old pair equalities can be padded by a common old point and the B₃ property applied. Inside the second range cancellation of s determines the old point. Hence the initial triples contain the same number of tail entries and exactly the same multiset of old entries. Cancel these old entries and the equal offset contributions. Dividing by L gives equality of the sums of up to three terms from T, whose unordered multisets agree by B₃, padding by a fixed tail point if needed. This proves the new row is B₃.

The construction respects truncation of T, giving an embedding of the full tree of normalized B₃ tails into the subtree rooted at P. The argument also works directly for an infinite T. A simpler version with r=3M+1 and L=3r+1=9M+4 makes P together with r a B₃ template modulo L: the ordinary intervals [kr,kr+(3−k)M], for k=0,1,2,3, are disjoint and lie below L.

## Comparing the finite optima

Take an optimizing T with t_i≤d_n i³. Since n≥2, d_n≥1/8 from the second term of any normalized row. For i≥1,
\[
    (m+i)^3-i^3\ge(m+1)^3-1 .
\]
For m=1, r/L=1/3≤7/8. For m≥2, r/L=1+s/L<3/2 and ((m+1)³−1)/8≥26/8. Consequently
\[
  r+L t_i\le Ld_n(m+i)^3 .
\]
The old entries satisfy their own deadline c_P. This proves the upper inequality in (1). The lower inequality holds because every rooted competitor is an unrestricted competitor. At n=1 the construction gives d_{m+1}(P)≤max(c_P,r/(m+1)³).

Both sequences of optima are nondecreasing under truncation. Applying (1) for all n gives the stated divergence equivalence. It remains open whether either sequence is unbounded.
