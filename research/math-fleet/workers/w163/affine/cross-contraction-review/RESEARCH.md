# Cross-contraction rank identity and exact isotropic rank-list fibers

Independent algebra review of W163 generation 22, pinned at 75f8656b88d9940ee02ac8e616f088ff46614180 and 2532c052d6bdbe35e61bc22ffca933d9aa0d0564. The live generation-22 owner remains active; this branch does not change either registry or the worker checkpoint. No claim of originality for the elementary matrix identities, and no root solution.

## 1. Retain the contraction rank, not only the residual restriction

For linear maps A,M:V->Z over any field, set C=A+M. Write R=ker M, R'=ker M^* (dual). Then

 rank A + rank C = rank M + rank(A^*|R') + dim(im A intersect im C)
                 >= rank M + rank(A^*|R') + rank(A|R).       (1)

Indeed im A+im C=im A+im M. Its quotient by im M is exactly the image of A in coker M, whose dual is A^*|R'. On R, A=C, so A(R) lies in the image intersection. This is ordinary dimension bookkeeping, not an assumed new rank inequality. For alternating forms, the two contraction ranks coincide. Thus

 rank A + rank(A+M) >= rank M + 2 rank(A:rad M->V*).         (2)

There is an exact slack interpretation: K=rad A intersect rad C=rad A intersect rad M. Images of rad A and rad C in the nondegenerate symplectic quotient V/rad M are mutually orthogonal (evaluate M on a vector from each kernel). Their dimensions are dim(rad A)-dim K and dim(rad C)-dim K. The slack in (2) equals rank M minus the sum of these two dimensions. Equality iff the two images are orthogonal complements. This also gives an independent proof of (2).

In a common-radical block step with W contained in rad M, let b=rank(A|W x W) and c=rank(A:W->V*). Both are fixed across the block fiber. The two drops from original ranks to b have sum at least rank M+2(c-b). The preceding block-profile argument used only rank M. More importantly, the contraction can rule out an entire fiber when 2c-b>r, even when b=0 and every M in the block has small rank. The next section establishes that individual rank bound exactly.

For an arbitrary M-isotropic W, set K=W intersect rad M, B=A|W, b=rank B, t=rank(M:W->V*), t0=rank(M:rad B->V*). The elementary identity
 rank(B:K->W*)=b-t+t0
 follows by rank-nullity on W, K, rad B and their intersection. From (2) (restrict the contraction domain to K and codomain to W*) obtain

 rank A + rank(A+M) >= 2b+rank M-2t+2t0.                  (3)

The earlier isotropic effective-rank penalty -2t can therefore be sharpened by +2t0, a quantity fixed by the common residual form B and the pair direction M. This is especially relevant when B has a large radical. It does not yield a T-independent positive entropy bound without further control of B.

## 2. Exact rank-list fiber recursion, including pure cross support

Let H be a scalar block, each M_lambda vanish on W x W. Fix a shifted scalar coset A_lambda=T+M_lambda (lambda in H); its restriction B to W is constant. Choose W=W1 direct sum W0, W0=rad B, with B1 nondegenerate on W1, b=dim W1. Choose any complement P to W in V. In binary coordinates:

 A_lambda = [[ B1, 0, E_lambda ],
             [ 0,  0, C_lambda ],
             [ E_lambda^t, C_lambda^t, D_lambda ]].

E,C,D vary affinely with lambda. Let F_lambda=D_lambda+E_lambda^t B1^-1 E_lambda; this is alternating. If b=0 omit the empty term. Let L_lambda=ker(C_lambda:P->W0*) and t_lambda=rank C_lambda. Then the exact formula is

 rank A_lambda = b+2 t_lambda+rank(F_lambda|L_lambda x L_lambda).    (4)

Proof: ordinary congruence Schur elimination of the invertible B1 block. Split W0 into a t-dimensional complement to the left kernel of C and that kernel; split P into a complement to L and L. The paired 2t square block is congruent to [[0,I],[I,D0]], invertible with lower-right inverse block zero. Its only cross term to L is on the second t coordinates, so eliminating it leaves F|L unchanged. The remaining left kernel contributes zero rows/columns. This proves (4), including all degenerate cases. Standard Schur complement rank additivity is prior art (Mathlib Matrix.rank_fromBlocks₁₁, see https://nla-lib.org/explore/statements/2c359366-8d29-533a-b8a7-149cc46a9841/). No novelty claimed for Schur elimination itself.

In particular for a fixed B and radius r, let s=floor((r-b)/2) if r>=b. If r<b the ball is empty. Otherwise every low-rank leaf satisfies rank C_lambda<=s. The scalar map lambda->C_lambda is affine rectangular, not alternating, and its image is a rank-metric code. Partition the scalar block into fibers of this map. Only cross patterns C of rank at most s survive. On each, L=ker C is fixed and the remaining budget is r-b-2rank C. This yields an EXACT disjoint recursive count of the original ball:

 sum_{C in C(H), rank C<=s} |{lambda:C_lambda=C, rank(F_lambda|ker C)<=r-b-2rank C}|.  (5)

Here C(H) denotes the affine image, including the correction. A simpler upper bound is |ker(linear cross map)| times the number of surviving cross patterns. If a subspace of cross directions has minimum nonzero rectangular rank >2s, each of its affine cosets contains at most one surviving pattern, by the triangle inequality. This gives scalar entropy even if all isotropic effective ranks from the preceding note vanish. It is conditional on B; retain the residual budget rather than substituting r for r-b.

For common-radical H all E and C are constant. Then (5) is one fiber, and F|L is an affine alternating code on the smaller vertex space L with budget r-b-2rank C. Its scalar linear part is exactly M_lambda|L. In terms of contraction rank c=b+t, the budget is r-2c+b, not the previous r-b. This exact recursion avoids losing the cross term in repeated common-radical steps.

## 3. Linearize the residual quadratic correction without fixing all cross coefficients

In an isotropic (not radical) block, the F correction is quadratic in E. On a fixed C-fiber, select any B1^-1-isotropic linear subspace J of W1*. Partition this fiber again by the composed affine map E_lambda:P->W1*->W1*/J. Each final fiber is a coset of the fixed scalar linear subspace
 G={g: C_g^lin=0 and im E_g^lin subset J}.
For lambda=lambda0+g in this coset,
 E_lambda^t B1^-1 E_lambda =
 E_lambda0^t B1^-1 E_lambda0 + E_lambda0^t B1^-1 E_g^lin
 + (E_g^lin)^t B1^-1 E_lambda0,
because the quadratic term vanishes by isotropy of J. Thus F_lambda|L is an AFFINE LINEAR alternating code on G, with explicit modified linear map. The residual list in (5) is now a sum of ordinary shifted alternating rank-ball counts; it is not necessary to fix E entirely. Any Lagrangian J has dimension b/2, reducing the number of E coordinates fixed from bp to bp/2 where p=dim P (actual scalar codimension may be much less). The same argument permits J depending on the C-pattern or L if E is first restricted to L.

This gives a two-stage cross-supported profile: rectangular rank-list deficit, then exact residual alternating rank-list deficit. The second stage may be trivial when G=0, and the first stage may have no deficit for a small B or dense low-rank rectangular list. Neither condition can be silently assumed.

## 4. Strict local example

Take W1 dimension b even, W0 and P each dimension d, and H the d-dimensional field multiplication matrices C_lambda on F_(2^d). All M_lambda are pure cross forms between W0 and P, zero on W1; every nonzero scalar has rank 2d and contraction rank d from W. Its old effective rank is 0. Set T equal to a nondegenerate form on W1 and zero elsewhere. If b+d-1>=2d and choose radius r=b+d-1, every nonzero raw scalar rank is <=r, so raw rank packing at radius r gives no restriction. But all C_lambda have rank d except zero; the exact conditional cross budget s=floor((d-1)/2) forces lambda=0. In fact for arbitrary shifted correction with the same B, each H-fiber has at most one surviving cross pattern since d>2s. Full d bits of conditional entropy are certified without using a common radical restriction or a positive old effective rank. This does not show a uniform all-T entropy deficit, and the direct structure also permits compression.

## 5. Integration and limits

Use (4)-(5) to replace a low-effective-rank isotropic block with an exact rectangular/alternating fiber decomposition. The meaningful next target is a uniform rank-list bound or inexpensive vertex restriction for the rectangular cross code in the conditional coset, with the actual residual budget and scalar kernel dimension tracked. A single bad correction with B=0 may defeat this certificate; no general dichotomy is claimed. This branch is independent review/research on a live parent's immutable inputs; no ownership write, no full root proof, no stock root checker, no READY_FOR_PUBLISH, no external credit or originality claim. W99 solved-elsewhere exclusions remain unchanged, W72 and W120 independent.
