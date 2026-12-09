# Alternating square-root criterion on the parity quotient

Independent continuation for Erdős 552(ii), not a proof of H2 or the root. W103's regular-factor reduction and rounded integer cuts, and G16's eigenspace and lifted-diagonal results retain attribution. No bibliographic priority claim.

## Characteristic two classification

Let V be a finite dimensional F2-space with nondegenerate alternating form b. Call T alternating if self-adjoint for b and b(v,Tv)=0. Every cyclic subspace is totally isotropic: b(v,T^(2a)v)=b(T^a v,T^a v)=0, and b(v,T^(2a+1)v)=b(T^a v,T T^a v)=0. By Bezout and self-adjointness the primary components are orthogonal and individually nondegenerate.

On an f-primary component of largest exponent d, choose x with annihilator f^d. Put R=F2[t]/(f^d), D=d deg f, and let ell:R->F2 take the coefficient of t^(D-1). The product pairing ell(pq) is perfect: for nonzero p of degree a<D, multiply by t^(D-1-a). Choose y in the primary component representing the linear functional b(p(T)x,y)=ell(p) by nondegeneracy. Then b(p(T)x,q(T)y)=ell(pq). Both cyclic spans are isotropic, each is a copy of R, their intersection is zero and their sum nondegenerate. T acts by multiplication by t on each; the form on their sum is b((p,q),(r,s))=ell(ps+qr). The orthogonal complement is invariant. Inductively T is an orthogonal sum of identical pairs of cyclic primary modules. In particular every elementary-divisor multiplicity is even, and the elementary divisors determine the alternating isometry class.

For an alternating B, write h_j(f) for half the multiplicity of f^j. It has an alternating square root if and only if, for every f, each maximal consecutive interval of positive h_j not containing 1 has even sum of h_j. Indeed f(T^2)=f(T)^2 over F2. A cyclic f^d contributes deg(f)*min(d,2a) to dim ker f(T^2)^a. Squaring splits its exponent into ceil(d/2), floor(d/2), ignoring zero. If b_d counts paired root summands, necessarily

    h_j = 2 b_(2j) + b_(2j-1) + b_(2j+1)     (j>=1).

This partitions the multiset of sizes into equal pairs, adjacent pairs and allowed singletons at size 1. No pair can cross a missing size. Conversely greedily pair sizes from largest down, using one copy of the next smaller size when an odd copy remains; the next size in the same original interval was positive and has not yet been used. At the bottom an odd remainder is allowed only at 1. This constructs b_d exactly when the criterion holds. Construct paired cyclic modules of the root with canonical forms. Its square is alternating and has B's elementary divisors, so an isometry transports the constructed square root to V. This is an exact linear algebra criterion, not an integral adjacency realization.

Dropping the condition b(v,Tv)=0, every alternating B has a self-adjoint square root: on each canonical pair R+R take S(p,q)=(t q,p). Direct substitution verifies self-adjointness and S^2=B.

## Graph application

For a simple C4-free graph of uniform degree parity p, let H be the zero-sum space in F2^N and V=H/rad(H). The radical is zero for odd N and span(1) for even N. The induced dot product is alternating nondegenerate. A1=p1, so A preserves H and the radical, and is alternating on V. From A^2=J+diag(g-1)-L we get B=(1+p)I+L on V. Every primary multiplicity of B satisfies the exact criterion. This includes every even-regular hypothetical H2 witness and irregular graphs of uniform parity. Use n_j=dim ker f(B)^j, with m_j=(2n_j-n_(j-1)-n_(j+1))/deg(f), to test without finding the adjacency. An isolated size j>=2 cannot have multiplicity 2 mod 4. For odd N a self-adjoint square root of the quotient extends on the orthogonal constant line by p; it has correct row-sum parity, but need not have zero diagonal. The even-order criterion does not claim a full-space lift.

## Exact separation

Start with a square binary incidence C whose row i contains i+{0,1,3,9} modulo N. At N=25 replace rows 6,7 by {6,7,9,16},{7,8,10,15}. Every row and column has degree 4, and distinct rows and distinct columns intersect at most once. det C=92412. Hence P=C^T C is positive definite with nonzero square determinant; L=3I+J-P is a simple 12-regular leave. C supplies the signed integer norm and rounded indicator-cut tests. On the 24-dimensional quotient the characteristic polynomial of P over F2 is (x+1)^8 (x^2+x+1)^2 (x^6+x^5+x^4+x^2+1)^2. Nullities of (P-I)^j for j=0,...,5 are 0,2,4,6,8,8: exactly two isolated size-four blocks. The interval {4} has odd half-count. A full symmetric binary root with correct row-sum parity exists, but no zero-diagonal symmetric binary root with that row sum. N=25 lies in H2's c=0 band.

At N=36,37 replace rows 2,24 by {2,3,5,25},{11,24,27,33}. Both satisfy the same incidence tests and lie in c=1's band. det C=-2749456 and 14131512 respectively. On their parity quotients the nullities of P^j are 0,2,4,4, giving two isolated size-two blocks. All three candidates are excluded. No assertion that they pass all previous modular-four or rational trace tests.

## Verification

The standalone audit (delivered alongside this checkpoint) used exact integer determinants, F2 ranks, and characteristic factorization. It checked 34 atlas graphs of uniform parity (19 irregular), 41 additional controls (including affine graphs of orders 32,192,832), 115 primary-factor comparisons, 16 nontrivial square-primary controls, all 65,536 half-count histograms of length 8 over {0,1,2,3}, and 59,049 root-count patterns. The larger affine controls use only x and x+1 primary factors. All three rectangular certificates passed their exact Gram tests and failed the alternating root criterion. The audit replay was byte-identical. The Lean candidate formalizes the scalar interval and isolated-block endgame only, not the normal form or graph theorem. No kernel verdict claimed before an actual checker succeeds. The universal forbidden-order H2 and root remain open.
