# Isotropic block profiles with exact cross-term penalty

W163 generation 22, follow-up to de7906ebe117577345ea92093eb3a9bc407c1303. This resolves the specific limitation of the common-radical profile argument: it extends to arbitrary common-isotropic restrictions, with an exact effective rank accounting for cross terms. Analytic research, not a root solution or priority claim.

## 1. Cross-term rank identity

Let M be alternating on a finite-dimensional vector space U, and let W<=U be M-isotropic (M|W x W=0). Put r=rank M and t=rank of the contraction map W -> U*, w -> M(w,-). Set N=W^{perp_M}={x:M(x,W)=0}. Then W<=N, codim_U N=t, and

    rank(M|N)=r-2t.                                     (1)

Proof: pass to the nondegenerate symplectic quotient U/rad M of dimension r. The image P of W is isotropic of dimension t (kernel of the contraction is W intersect rad M). N is the full inverse image of P^perp. In the quotient the orthogonal has dimension r-t and radical exactly P, because (P^perp)^perp=P and P<=P^perp. Its rank is r-2t. Pullback through rad M does not change rank. In particular 0<=2t<=r. The identity includes r=0 and W=0 and works over arbitrary fields for alternating forms.

## 2. Strengthened rank-pair inequality

For any alternating A on U and M-isotropic W, with r,t as above,

    rank A + rank(A+M) >= 2 rank(A|W) + r-2t.           (2)

Indeed restrict both A and A+M to N. There W lies inside the radical of M|N. Apply the earlier radical rank-pair inequality on N; the rank of A on the full radical is at least rank(A|W). Rank cannot increase on restriction, and (1) supplies the effective rank. This argument avoids any simultaneous elimination of nonzero cross blocks.

The penalty 2t cannot in general be lowered. For even t>0, choose U=W direct sum W' direct sum Z with dim W=dim W'=t and dim Z=q even. Let J be the t-dimensional standard symplectic matrix (J^-1=J) and J_q a symplectic matrix on Z (empty for q=0). In these coordinates choose

    A = diag(J,0,0),
    M = [[0,I,0],[I,J,0],[0,0,J_q]]               (over F2).

Here M is alternating, W isotropic with contraction rank t, rank M=2t+q. The Schur complement of J in the W+W' part of A+M is J-I J^-1 I=0, so rank(A+M)=t+q, rank A=rank(A|W)=t. Equality holds in (2) for every such t,q. In particular q=0 refutes the naive use of raw rank M in a nonradical step, even with both original forms restricting to a nondegenerate W.

## 3. Full isotropic block profile

Retain the setup and notation of block-rank-profiles, but replace the common-radical steps by ANY nested vertex spaces U_i<=U_(i-1) with M_b|U_i=0 for all b in H_i. The actual cost is c_i=dim U_(i-1)-dim U_i. For b in H_i define

    D_i^eff(b)=rank(M_b|U_(i-1)) -
               2 rank(U_i -> U_(i-1)^*, x -> M_b(x,-)).

This is nonnegative by (1). Earlier scalar blocks vanish on later restrictions; for each pair in a block fiber (2) proves exactly the previous rank-pair inequality with D_i^eff in place of D_i. Therefore ALL the results of the preceding block-profile note apply with this replacement: spectrum envelope, coset Laplace product, weighted Hamming tail, and the conditional list-entropy certificate. Nothing else in those proofs requires the radical hypothesis.

This provides a cost-versus-entropy optimization over common-isotropic subspaces rather than just common radicals. E.g. a field-trace block H of dimension b on F_(2^b)^(2L), repeated L symplectic copies, has rank q=2bL for each nonzero scalar. Choose a common isotropic W containing the first coordinate on L/2 copies and zero on the other copies (L even). Include the ambient radical coordinates outside the block. Each nonzero scalar has contraction rank bL/2=q/4. The vertex cost becomes 3q/4 instead of q; the effective rank becomes q/2. If the rank-ball radius is r<q/4, the weighted tail still certifies at most one low-rank scalar per H-coset, exactly the same full b bits as the common-radical choice, with strictly fewer vertex dimensions removed. More generally one can reserve different fractions of the repeated copies to trade rank thresholds against vertex dimension. This does not assume any symplectic feature pairing on H and is valid for any shifted correction T.

The improvement matters when constructing a long profile with a vertex budget, or when large scalar subspaces already become isotropic under a cheap restriction but are not radical. Their raw rank is not the correct entropy signal; the residual rank on their own orthogonals is. It does not give a general lower bound on this effective spectrum for arbitrary feature maps. The remaining hard case includes dense conditional rank slices with small effective spectral profiles, including scalar directions whose full rank is cross-supported. Seek a joint restriction that either removes that cross support cheaply or reveals many independent effective-rank blocks. The exact root remains open; no stock root checker or READY_FOR_PUBLISH.

## 4. Verification

The audit adapts the earlier deterministic block-profile implementation to random common-isotropic steps, starting with their common radical and greedily extending by vectors compatible with the entire scalar group up to a randomized target. It checks the exact orthogonal rank formula and strengthened rank-pair inequality, then both complete multi-block probability bounds using dyadic integer arithmetic, with arbitrary affine corrections. It also checks the nine sharp cross-term examples above. No floating point arithmetic is used. The full matrix and asymptotic arguments are analytic; external originality is unconfirmed.
