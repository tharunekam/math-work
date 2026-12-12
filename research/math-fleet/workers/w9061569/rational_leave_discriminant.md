# Rational discriminants of adjacency-square eigenspaces

Scope: new rational, rather than isolated finite-field, necessary condition. It applies to irregular original graphs as well. Preserve W103 attribution for rounded indicator cuts. No root proof, no claim of universal forbidden orders or of novelty relative to all external literature.

## General theorem

Let A be a rational symmetric matrix, P=A^2, q>0 rational nonsquare, W=ker(P-qI) over Q. Then W is invariant under A, and A|W makes it a vector space over K=Q(sqrt(q)) of dimension m (dim_Q W=2m). Let Delta be the square class of the determinant of the usual dot product on W. There is an alpha in K^* with

Delta = q^m Norm_{K/Q}(alpha) modulo rational squares.

Proof: take K-basis v_1,...,v_m and rational basis (v_i,A v_i). In that basis the dot-product Gram matrix is [[X,Y],[Y,qX]], X_ij=<v_i,v_j>, Y_ij=<v_i,A v_j>; symmetry of A makes Y symmetric. The invertible matrix [[I,I],[I/sqrt(q),-I/sqrt(q)]] congruence-diagonalizes it over K to diag(2(X+Y/sqrt(q)),2(X-Y/sqrt(q))). Taking determinants gives det(Gram)=q^m Norm(det(X+Y/sqrt(q))). Positivity ensures nonzero determinant. Rational change of basis affects determinant only by a square.

Write q0 for the positive squarefree class of q, and c for the positive squarefree integer representing Delta/q0^m. For any odd prime p dividing q0, write u=c/p if p divides c, else u=c. Necessarily u is a nonzero quadratic residue modulo p if p does not divide c; if p divides c then u*(-q0/p) is a quadratic residue modulo p. Indeed the terms in a^2-q0 b^2 have respectively even and odd p-adic valuations. They cannot cancel. The normalized unit residue is a square if the first term dominates and -q0/p times a square if the second dominates; multiplication by rational squares preserves these conditions. This is valid even when other eigenvalues of P collide with q modulo p; no separable mod-p spectral projection is needed.

In particular, if m is odd, Delta is a square, and some p=3 mod 4 divides q0, no rational symmetric square root can exist: c=q0, and the required residue reduces to -1 being a square. Equivalently norm -1 in Q(sqrt(q0)) is impossible by the elementary primitive integer descent modulo p. For q0=15 the descent is certified by the mod-nine test.

For an actual C4-free graph P=A^2=diag(g-1)+J-L, with L its leave and g the original degree vector. Thus this theorem applies to the exact graph-shaped Gram matrix regardless of original regularity. It is stronger than even nonsquare eigenspace dimension alone.

## Order 4000 SRG survivor

Assume the previously unresolved regular-original-degree-63, leave-SRG(4000,93,8,2) candidate. The leave eigenspaces of 93,13,-7 have dimensions 1,1395,2604, and the original square eigenvalues are 3969,49,69 respectively. Let W be the last eigenspace, and Delta its rational dot-product determinant class.

For a prime ell not dividing 20*100, the rational orthogonal projector onto W is an integral endomorphism over Z_(ell): it is (L-13I)(L-93I)/((-7-13)*(-7-93)). Its image and kernel split the unimodular ambient lattice orthogonally. The restricted Gram determinants are units in Z_(ell) (choose bases over this PID and take determinants of the direct orthogonal sum). Hence Delta is one of 1,2,5,10. Here m=1302 is even; the norm condition at 3 and 23, each of valuation one in 69, says Delta must be a square residue at both primes. Of these four classes only 1 survives.

Thus the rational dot-product determinant of W must be square. The 13-eigenspace determinant class is 10, since the orthogonal sum of the three eigenspaces is the standard rational space and the 93-eigenspace has basis 1 of norm 4000 (class 10).

There are explicit integer principal-minor certificates. The -7 and 13 projectors are respectively (650I-50L+J)/1000 and (40L+280I-J)/800. Every nonzero principal minor of order 2604 of 650I-50L+J is an integer square; every nonzero principal minor of order 1395 of 40L+280I-J is five times an integer square. Proof: a full-rank principal minor of an orthogonal projector is the Gram determinant of a rational basis consisting of projected coordinate vectors. The scaling factors have square classes 1000^2604=1 and 800^1395=2. Integrality turns rational square factors into integer square factors, because 5 is squarefree.

Moreover rank(A mod 3)=2697 and rank(A mod 23)=2698. At each prime the three leave eigenspaces split integrally (all spectral gaps 20,80,100 are units). On W the matrix satisfies A^2=69I. Its mod-p rank is at most 1302 by square zero. Its determinant has p-valuation 1302, which bounds its nullity by 1302 (Smith normal form over Z_(p)), so the rank is exactly 1302. On the 13-eigenspace A^2=49I gives rank1395. The principal contribution is 0 at 3, 1 at 23. These are necessary conditions on actual compatible graphs; they do not establish nonexistence of the parameter profile.

## Infinite separation below the square

Let s be any positive odd integer, h=3s^2, d=6h, M=36h-3, N=hM=d^2-d/2. Let H be a disjoint union of b=12h-7 triangles, three C4 and one C6. It has M vertices. Replace each vertex by an h-clique and each base edge by the complete bipartite join of its two cliques; the resulting prescribed leave L is (3h-1)-regular. The graph-shaped Gram Q=(d-1)I+J-L has diagonal d, off-diagonal 0 or 1, row sum d^2. Its exact eigenspaces are

* d^2: principal dimension one;
* 3h: dimension b+3=12h-4 (base component contrasts);
* 4h: dimension 2 (C6);
* 5h: dimension 6 (three C4 opposite-fiber contrasts);
* 6h: dimension 2b+2+M(h-1);
* 7h: dimension 4.

This follows from clique extension: a base eigenvalue lambda becomes h(lambda+1)-1 in the constant-on-fiber subspace; fiber contrasts give -1. Q is positive definite. Every nonprincipal multiplicity is even. Since 3h=(3s)^2, choose signs on this square-eigenvalue subspace with imbalance -6s, giving trace -18s^2=-d; on each other even-dimensional rational eigenspace use 2-by-2 companion blocks of square qI and trace zero. Together with the principal action d this yields a rational (not symmetric) square root of Q of trace zero fixing 1 up to d, and with column sums d as well. Its existence implies the determinant is square. It is not claimed to have zero diagonal or binary entries.

All W103 rounded indicator cuts hold. For an indicator of a-set with da<=N, the minimum sum of squares of N integer coordinates of sum da is da; Q-energy is da+a(a-1)-2 e_L(S)>=da. Complement gives the same centered energy. For N/d<=a<=N/2, Q on 1-perp has smallest eigenvalue d/2, hence the centered energy is at least (d/2) a(1-a/N)>=(N/2)(1-1/d)>=N/4, whereas the rounding penalty N frac(da/N)(1-frac(da/N)) is at most N/4. All sizes are covered.

But the 5h eigenspace has a rational orthogonal basis of six opposite-fiber differences (norm squared 2h), so its determinant class is square and m=3 odd. Its eigenvalue 5h=15s^2 has squarefree class 15, with 3 ramified and -1 nonsquare modulo 3. The norm theorem prohibits every rational symmetric square root. In particular no actual d-regular original graph has this leave. This separates positivity, square determinant, nonsymmetric rational trace-zero row/column-sum square root and all rounded indicator cuts. All square eigenvalues of Q are divisible by 3, so an argument requiring isolation of the target eigenvalue modulo 3 is inapplicable. No claim that the family passes earlier general Jordan/Witt tests. Orders are BELOW the square, not the fixed-offset midband; the family is not new universal forbidden Ramsey orders.

## Exact checks

Local audit erdos552_rational_discriminant_audit.py and JSON: 90 actual connected atlas graphs, 85 irregular; 17 nonsquare integer eigenspaces; 7 ramified odd-prime checks; 6 controls in which the nonsquare discriminant is forced; four genuine projective plane incidence graphs (q=3,5,7,11); 4374 mod-nine rows; 101 separating parameters. Explicit first leave N=315,d=18: rank(Q-15I) modulo 101 is 309, and six exact independent eigenvectors prove rational multiplicity 6. Two executions byte-identical. SHA256 source a5554a25543331e8ae5633d26f5343f6643c4c397bac2a746e04f7b024c3e256; result 545ce784b3e99cfd4a70878bfc483d769d09fe24935c05c93c38e16763f653a8. New auxiliary source LeaveRationalDiscriminant.lean, checker requested; do not claim acceptance without receipt. Full determinant, rational lattice and graph extraction are mathematical proofs, not end-to-end Lean.
