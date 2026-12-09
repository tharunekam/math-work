# Uniform low defect rank does not control scalar centralization

Exact target Erdos161.erdos_161.parts.i, independent review of generation 25 (base 1bd51f3c5864f43dbe57a704218374db558978db). This is a counterexample to the proposed next auxiliary implication, not a counterexample to the Ramsey statement or to the preceding centralization theorem.

## Construction

For every n>=1 use H=F_2^n and U=F_2 e_0 + H. Let T_x on U have blocks
    T_x = [[0,x^t],[x,0]].
On V=U direct sum U*, with canonical alternating pairing M, use P_x=diag(T_x,T_x^t). Then P_x is M-selfadjoint and M(v,P_x v)=0, since the two cross terms coincide. It is an affine (indeed linear) family of the precise tilted symplectic type used by centralization-slices/RESEARCH.md. Set q=n+1, F_x=P_x^2+P_x. Its first block f_x is
    f_x = [[x^t x,x^t],[x,xx^t]].
For x=0 rank f_x=0. For x nonzero its action factors through the surjective map (a,v)->(a,x^t v); the image is (s a+b, x(a+b)), where s=x^t x. If s=1 the two coordinates coincide and rank is one; if s=0 the map on the two coordinates is invertible and rank is two. Therefore rank F_x is 0,2,4 respectively and the uniform mean is exactly 3-4/2^n. The rank-four ball has density one, irrespective of n.

## Every centralizing affine slice has at most two points

The lower-right n by n block of [f_x,T_y] is xy^t+yx^t. For x,y independent this is nonzero: choose a coordinate i with x_i=1; if all entries of the block vanished then y_j=y_i x_j for every j, a contradiction. Conversely if either vector is zero or they coincide, [f_x,T_y]=0 since f_x is a polynomial in T_x. Thus [F_x,P_y]=0 iff x=0 or y=0 or x=y. On any scalar slice centrality of all defects with all family operators therefore implies at most one nonzero point. Every singleton and every line through zero is central; no other positive-dimensional affine slice is central. Maximum central leaf density is 2^(1-n), codimension n-1; in a partition at most one two-point leaf is possible. The density-one rank-four list cannot be retained on any low-codimension centralizing affine slice, despite its mean rank bounded by 3. This directly rules out the suggested entropy-only scalar centralization bound independent of scalar dimension.

## Variation dimension remains maximal on every affine slice

Let S=a+K, dim K=m, and choose basis u_1,...,u_m. The polarization block of f is
    b(u,v) = diag(0,uv^t+vu^t).
For the basis pairs i<j these are independent: choose a linear left inverse L for the n by m matrix with columns u_i and apply L(-)L^t to obtain the independent elementary alternating matrices. The polarization span therefore has dimension binom(m,2). Every difference f_{a+x}+f_a has off-diagonal star x, and the difference span contains the polarization span by taking sums of four values. The star projection maps the difference span onto K, so its dimension is at least m+binom(m,2). Quadratic expansion on the chosen basis gives the reverse bound: each difference is a sum of the m basis differences and the binom(m,2) polarizations. Doubling is injective, hence the same formulas hold for P's defects:
    c(S)=m(m-1)/2, d(S)=m(m+1)/2.
The bound is maximal for quadratic maps and is unaffected by translating the slice. In particular no entropy-to-d+c bound depending only on radius and density can hold even after bounded scalar codimension. For n large and rank radius 4, c+d=n^2.

## Vertex compression is nevertheless cheap

This family already preserves the canonical Lagrangian U in V. More directly remove the two hub coordinates e_0,e_0* and restrict to W=H direct sum H*. W is nondegenerate for M and has codimension two. For x arbitrary T_x sends H into the hub, and T_x^t sends H* into its dual hub. Thus M(w,P_x w')=0 for all w,w' in W. In particular the original forms have a common isotropic restriction of dimension n after taking a Lagrangian of W, without any scalar entropy loss. The distinction is crucial: a large defect variation span may come from a common small contraction support even when centralizing all P_x requires essentially all scalar dimensions.

The next valid approach must allow vertex compression before scalar centralization, or exploit common low-rank contraction supports directly. This obstruction does not by itself give a general hybrid dichotomy. A candidate test is to bound a hub-like common support for low-rank quadratic lists, rather than their coefficient span dimension. The example is elementary block matrix algebra; external originality not established. Related bounded-rank matrix-space theory is relevant (Flanders, Atkinson-Lloyd compression spaces), but no claim of a new upstream result is made.

## Evidence and ownership

Exact deterministic finite audit checks the full rank formula, commutator block, central slice classification, polarization and variation dimensions for all n<=7 with 180 sampled affine slices per n. It ran twice in the JS tool, not a Lean kernel. Pinned helper verification is separate and the root remains open. Generation 25 live with no offered support scope, so this isolated review does not change STATE or registry. Original hosted verification 47511497103 independently reconfirmed successful; latest 48234554528 was queued. W99 exclusions unchanged; W72 fresh receipts/API unavailable; no duplicate delivery; W120 untouched.
