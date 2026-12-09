# Block-toggle defect compression via symmetric cut-rank completion

W163 generation 26; exact target Erdos161.erdos_161.parts.i. Integrates generation-25 counterexample 42a28ab1a0ebf0989e77947add39a80592258162. This is an analytic structural theorem, not a root proof or external originality claim.

## 1. A block cut-rank completion lemma

Let A be a symmetric binary matrix on a direct sum of b coordinate blocks V_i, of maximum dimension B. Put
    k = max_{S subset [b]} rank A[V_S,V_{S^c}].
There exists a symmetric matrix C agreeing with A on every off-diagonal block such that
    rank C <= 2 k min(k,B) + 4k.                                    (1)
No number-of-blocks factor occurs. Diagonal blocks of C are allowed to be symmetric rather than alternating; that freedom is essential in this construction. If k=0 take C=0.

Proof. Pick a cut attaining rank k and an invertible k by k pivot submatrix D=A[R,T], where R and T are coordinate subsets of the two opposing sides. Let H be the union of all blocks touched by R or T and K the union of the remaining blocks. H consists of at most 2k blocks. On K define
    L = A[K,T] D^{-1} A[R,K].
It has rank at most k. For two coordinates u,v in distinct K-blocks, R union {u} and T union {v} lie in disjoint sets of blocks. The corresponding enlarged square submatrix has rank at most k, because it embeds into some block cut. The one-entry Schur complement is therefore zero, so L_uv=A_uv. Thus L+L^t is alternating and block diagonal on K, of rank at most 2k.

For every alternating binary matrix D' of rank 2r there is a matrix N' of rank at most r satisfying N'+(N')^t=D': use a congruence to r hyperbolic planes and replace each plane by one of its two off-diagonal units. Apply this separately to the blocks of L+L^t and let N be their direct sum. Its rank is at most half rank(L+L^t), hence at most k. The matrix C_KK=L+N is symmetric, agrees with A off the diagonal blocks, and has rank at most 2k.

Take C_HK=A_HK, C_KH=A_KH and C_HH=A_HH off its diagonal blocks, with zero diagonal blocks on H. The two cross rectangles contribute total rank at most 2k. For each H-block i its block row of C_HH has rank at most min(k,dim V_i), because it is a submatrix of the singleton cut A[V_i,V_{i^c}]. Stacking at most 2k such rows costs at most 2k min(k,B). Sum the three rank bounds to get (1). This also gives the instance-dependent bound rank C <= sum_{i in H} min(k,dim V_i)+2 rank A[H,K]+rank L+rank N. The proof uses only elementary Schur complements and alternating congruence; no rank-completion optimality claim.

## 2. Symplectic application to affine idempotent-toggle families

Let (V,M) be a nondegenerate alternating binary space of dimension 2q. Let V=orthogonal direct sum V_i, each symplectic, and E_i the associated projections. Let E be a binary linear code in F_2^b, interpreted as the directions E_x=sum_i x_i E_i. Assume that the b coordinate characters on E are pairwise distinct; indistinguishable blocks may first be merged. Let P+E_x be a family of M-selfadjoint operators for which M(v,(P+E_x)v)=0, and F_x=(P+E_x)^2+(P+E_x). Write mu for the uniform mean rank F_x on this affine family.

The code cut rank
    k_E=max_{x in E} rank (MP)[V_{supp x},V_{supp x^c}]
satisfies k_E<=mu. Indeed E_x^2=E_x, so for every y in E,
    F_{y+x}+F_y=[P+E_y,E_x]=[P,E_x].
The last equality uses pairwise commutativity of the block projections. Its rank is exactly twice the cross-rectangle rank, since in the M-orthogonal split its two off-diagonal blocks are adjoints and its diagonal blocks vanish. Average rank(F_{y+x})+rank(F_y)>=rank([P,E_x]) over y. All cross blocks of MP are unchanged across the affine code coset.

If E=F_2^b, all cuts are code cuts and k=k_E<=mu. More generally the next section controls k when E is near-full. Apply (1) to A=MP, with k the maximum over all block cuts.

Claim: on a symplectic binary space, every symmetric bilinear form B' (not necessarily alternating) shares a Lagrangian with M. In operator terms its M-selfadjoint operator T preserves some M-Lagrangian. For nonzero dimension take an irreducible factor p of the minimal polynomial of T with nonzero ker p(T); choose nonzero v in that kernel. Its cyclic subspace U is a simple F_2[t]-module isomorphic to F_2[t]/p. Every field element there is a square. Consequently for each polynomial f, f(T)v=g(T)^2 v for some g and M(v,f(T)v)=M(g(T)v,g(T)v)=0 by selfadjointness. All pairs of cyclic vectors are orthogonal by the same argument, so U is isotropic and T-invariant. U^perp is T-invariant as well; induct on the symplectic quotient U^perp/U and lift its invariant Lagrangian. This establishes the claim, including the case of nonalternating B'.

For each i apply the claim on V_i to the symmetric diagonal block A_ii+C_ii. Their Lagrangians sum to W, dim W=q. The block-diagonal form A+C vanishes on W, as do M and all M E_i. Restrict C to W. Any symmetric binary form of rank r on a space of dimension d admits a totally isotropic subspace of dimension at least d-ceil(r/2): split its radical, then split off anisotropic one-dimensional summands until the remaining form is alternating, take one vector from each hyperbolic plane, and pair orthogonal anisotropic lines (the sum of their generators is isotropic). Thus a subspace W' of W of dimension at least
    max(0,q-k min(k,B)-2k)                                          (2)
annihilates C, hence A, M, and all original family forms. It even annihilates all block toggles, whether or not they are in E. This is a vertex restriction with no scalar loss. In the full-toggle case and B bounded, the cost is linear in mu; for general block sizes it is at most floor(mu)^2+2 floor(mu).

This can be applied to a larger affine operator family containing the code directions as a scalar subspace of codimension s. Choose a coset of that subspace with no increase in uniform mean defect rank, use (2), then impose the s additional alternating forms by greedy common isotropic extension. In a current j-dimensional common isotropic subspace the simultaneous orthogonal complement has codimension at most s*j and contains that subspace. The resulting lower bound for all original forms is ceil(max(0,q-k min(k,B)-2k)/(s+1)). No assumption of central defects was needed.

## 3. Near-full toggle codes with few missing selectors

Let d=b-dim E. Choose systematic coordinates J of size b-d. Every binary mask agrees with some codeword on J. If rho_i is the rank of the singleton cross cut for missing coordinate i, then
    k <= k_E + sum_{i not in J} rho_i.                               (3)
Indeed the commutator with an arbitrary selector is the sum of the commutator with that codeword and at most d singleton commutators. Divide the rank triangle inequality by two.

For d>=1 each missing coordinate can be separated from all other coordinates using at most t=2+ceil(log_2 d) codeword cuts. To see this, regard systematic coordinates as independent bits z_j, so a missing coordinate is a linear form l(z). If its support size is even (including zero), z=all ones separates l(z)=0 from every systematic coordinate. If its support size is odd, it cannot be a singleton because coordinate characters are distinct. Choose two different support positions a,b, using z=all ones except a and z=all ones except b. On each choice l(z)=0; the two cuts together separate the missing coordinate from every systematic coordinate. To separate it from the other d-1 missing characters, take ceil(log_2 d) independent uniform codewords. Each distinct pair of characters is equal on a random codeword with probability 1/2, and a union bound gives failure probability <=(d-1)/2^ceil(log_2 d)<1. For d=1 no extra words are needed. The rank of the singleton cross matrix is at most the sum of the ranks of its restrictions to the columns separated by these cuts (assign each column to one separating cut). Each restriction lies in a code cut, so rho_i<=min(dim V_i,t k_E). This proves
    k <= k_E + d min(B,(2+ceil(log_2 d)) k_E),                        (4)
with k=k_E for d=0. In particular for bounded missing-selector count d and bounded mean defect rank, (2) loses only boundedly many vertex dimensions, independent of the number and sizes of eigenblocks. For a completely general code, a separate union bound gives rho_i<=ceil(log_2 b) k_E, usable instead if smaller. The obstruction is now lack of enough idempotent selectors (or large code deficiency), rather than the defect variation dimension alone.

## 4. Strict separation from scalar-only centralization

For odd b>=3 and arbitrary h>=1 let each V_i have dimension 2h, with a distinguished symplectic plane. On the sum of these planes set P=J_b tensor I_2 (J_b the all-ones matrix), zero on their orthogonal complement. Take all full-block projections as directions. All operators are M-selfadjoint with M(v,P_x v)=0. Since b is odd P^2=P. On the active planes
    F_x=(1 x^t + x 1^t) tensor I_2,
and on the remaining coordinates the defects vanish. Rank F_x is 4 for nonconstant x and 0 for the two constant x. Mean rank is 4(1-2^(1-b)). All nonzero directions have rank >=2h, which can be arbitrarily large, despite the bounded defect radius.

For fixed nonconstant x, centrality with P_y is equivalent to [F_x,P_y+P_x]=0 (a polynomial defect commutes with P_x). The nonzero off-diagonal blocks of F_x form the complete bipartite graph between the two bit classes of x. Commuting with a block selector z=x+y forces z_i=z_j across each such edge, hence z constant by connectivity. Thus every centralizing affine slice has dimension <=1. The polarization span is zero but the variation span has dimension b-1, because x -> 1 x^t + x 1^t has exactly the constant kernel. Previous scalar-only d+c can grow without bound; rank radius remains four and no uniformly bounded-rank direction need be present. Here k=2 and a direct common Lagrangian has dimension q (take the same isotropic line in each active plane and Lagrangians in the other coordinates). The new theorem gives a dimension-independent loss bound even without exploiting that special exact Lagrangian.

## 5. Verification and limits

Deterministic audit.cjs exhaustively covers all off-diagonal scalar-block binary matrices through dimension five; random block completions, exact Schur and symmetry corrections, cut defect ranks, systematic-code separating covers, common Lagrangians for small symmetric residual forms, and the explicit centrality obstruction. The exact immutable committed source replay agrees with audit.stdout. Finite evidence does not establish the analytic statements. Six Lean helper candidates check ring identities, the square-root isotropy identity and rank-budget arithmetic under the pinned hosted toolchain; local Lean is unavailable. No exact upstream root checker was run. Source context: preceding mean-rank compression and centralization-slices research; the prior star obstruction; elementary symplectic linear algebra and Schur complements. A targeted search for maximum-cut-rank versus block-diagonal completion did not establish external originality.

The remaining step is to find a large family of (possibly approximate) idempotent directions or an economical alternative for scalar codes of large deficiency; mean defect rank alone does not yet force such a family. The general Ramsey root remains open. Public exact page remains open with one other live public agent on the latest observation; Brave originating browser context unavailable. Original run 47511497103 successful. W99 exclusions unchanged (1426878, 1427141, 1427223, 1427281); W72 signed 36121/36124 not refiled, fresh receipt and solved-elsewhere retrieval failed; W120 untouched. No READY_FOR_PUBLISH or originality claim.
