# Lifted bottom-of-chain marks and the joint hollow trace obstruction (G23)

Scope: actual C4-free adjacency squares P=diag(g-1)+J-L; both regular and irregular degree vectors. This strengthens odd_prime_marked_trace.md and is not the Ramsey root. Preserve W103's rounded-cut attribution. It uses the current G23 lane, not the independent regular deletion/surgery support lane.

## 1. The missing filtration

Work over an odd-characteristic field (a splitting field if necessary). Suppose B=A^2 and A is self-adjoint for the ambient nondegenerate symmetric pairing. Let X,Z be the paired Krylov matrices with AX=Z, as in the earlier marked proof. Their column space U=im X is A- and B-invariant. For graphs, the initial pair is (1,g). The induced marked map on U must be well-defined.

At a square nonzero eigenvalue lambda=mu^2, set D=B-lambda I. As before,

    W_j = ker D^j / (ker D^(j-1) + D ker D^(j+1)),
    beta_j([x],[y]) = <x,D^(j-1)y>.

The form is nondegenerate by ker D^j perp = im D^j; the denominator is exactly its radical on ker D^j. In addition there is a canonical isomorphism, by the bottom map Q=D^(j-1),

    W_j -> (ker D intersect im D^(j-1)) / (ker D intersect im D^j).

Indeed Q ker D^j = ker D intersect im Q; Q maps the denominator to D^j ker D^(j+1) = ker D intersect im D^j. If Qx=D^j z with D^(j+1)z=0, then x-Dz is in ker Q, proving injectivity. The map commutes with the action induced by A. In contrast to the former test, this detects marks lying at the bottoms of long chains, even when they vanish in W_j as ordinary representatives.

Define U_+ and U_- as the +/-mu eigenspaces of the forced partial root on U intersect ker D. For j>=1, set

    V_j^sign = {x in ker D^j : Q x in U_sign},
    S_j^sign = image(V_j^sign -> W_j).

Every S_j^sign lies in the respective +/-mu eigenspace of the induced root T_j. In fact Q(Ax-sign*mu*x)=0, so the residual lies in ker Q, a denominator summand. This argument also proves opposite-sign orthogonality directly by self-adjointness and commuting Q with A. The old sign subspace (from U intersect ker D^j) is contained in S_j^sign: Q carries its representatives into U intersect ker D and commutes with A, and the primitive sign projection is represented by (A+/-mu I).

Write d'_sign=dim S_j^sign and rho'_sign=dim radical(beta_j restricted to S_j^sign). The nondegenerate sign spaces of T_j therefore force

    d'_+ + rho'_+ <= t_j <= b_j-d'_- - rho'_-.

This is at least as strong as the previous interval. Indeed d+rho=2 dim S-rank Gram(S) is monotone under inclusion, since adjoining one vector increases Gram rank by at most two. The trace weights j*Tr(mu)*(2t_j-b_j) remain exactly as in the earlier theorem. A hollow adjacency requires zero trace; this is a necessary test, not general sufficiency.

All quantities are computable from B,X,Z alone. Let K_j be a basis matrix for ker D^j and N0 a basis matrix for ker(DX). Then U_sign is spanned by columns of (Z+sign*mu X)N0. Solve the homogeneous system

    [ Q K_j | -(Z+sign*mu X)N0 ] (a,b)^T = 0.

The first block of a kernel basis yields representatives K_j a of V_j^sign. Use K_j^T Q to detect their primitive quotient classes, retain independent columns, and compute their Gram rank with Q. This avoids choosing a square root or factoring a Jordan basis. For a general irreducible square primary the same computation over its residue/splitting field respects conjugation.

A further necessary image-filtration condition, valid for every polynomial f, is: Xa in im f(B) implies Za in im f(B), since A commutes with f(B). If K spans ker f(B), symmetry gives im f(B) = (ker f(B))^perp. Thus

    ker(K^T X) subset ker(K^T Z).

This applies also at zero or nonsquare primaries. The audit checks it on every split primary power, including zero and nonsquare eigenvalues.

## 2. Strict graph-shaped irregular separation over F5

Let C be the 5 by 5 binary cyclic vertex-edge incidence I+S (S cyclic shift). Let M be the symmetric projective-plane incidence on the 13 normalized nonzero projective triples of F3, with entry 1 iff their dot product is zero. Each row/column of M has four entries, and distinct rows meet once; hence M^2=3I+J. Let

    R=diag(C,C,M), P=R^T R, g=(2 repeated 10,4 repeated 13).

R is binary, square, has matching row/column degree vectors and even total degree 72, and both row and column Gram off-diagonals are at most one. Thus P is a genuine prescribed graph-shaped irregular Gram candidate with all signed integer norm-and-sum tests (including W103's rounded cuts) supplied by R. P is positive definite over the reals (the cyclic C is invertible because 5 is odd, and M^2=3I+J positive definite), and has square integer determinant. It is disconnected and has minimum degree 2, not a scalable Ramsey-band obstruction.

In F5 the two cycle blocks have sole eigenvalue 4. With D=C^T C-4I, one has D^3=0, rank D=3, D^2=J_5 of rank 1, so each contributes Jordan blocks of lengths 3 and 2. This also follows from D=(S-I)^2/S and (S-I)^5=0. The projective block has eigenvalue 1 on its constants (dimension one, norm 13=3) and nonsquare 3 on its nondegenerate centered space (dimension 12). It contributes exactly 4 to any marked trace, because A must act as 4=-1 on its constant vector; the nonsquare primary contributes zero. Distinct primaries allow the paired Krylov marks to separate the projective and cycle constants. On the cycle constant vector v=(1_5,1_5), the forced image is 2v. The old primitive test sees no nonzero mark on either length 2 or 3, since v lies in ker D and both lengths exceed 1. But the new length-three bottom map sends x=(e_0,e_0) to v. The primitive norm beta_3(x,x)=2 is nonzero, so the positive sign multiplicity t3 is at least one. The length-two sign count t2 remains unrestricted.

The full marked trace is therefore constrained by

    4 + 4(2t2-2) + 6(2t3-2) = 0 mod 5,
    0<=t2<=2, 1<=t3<=2.

The scalar equation with 0<=t3<=2 has the unique solution (t2,t3)=(2,0), excluded by the lifted mark. The old trace set was all five residues; the new set is {1,2,3,4}. This is a strict separation from the previous joint marked trace test, not merely from unmarked trace or degree compatibility separately.

Both separate relaxations have explicit roots. On a cycle block, Aplus=2I+4D+D^2 is a symmetric polynomial square root of 4I+D mod 5 and maps 1 to 2*1. On the three-dimensional D-invariant span of e0,De0,D^2e0 the Gram matrix is nondegenerate (anti-diagonal 1), so the orthogonal projector E3 commutes with D. The symmetric root Aminus=(I-2E3)Aplus acts with negative sign on the length-three chain and positive on length two; its trace is -2=3 mod5. Therefore diag(Aplus,Aplus,M) is a marked symmetric root of trace 4; diag(Aminus,Aminus,M) is an unmarked symmetric trace-zero root. The latter does not have the prescribed degree image. No simultaneous marked trace-zero root exists. The exact integer incidence and both modular roots are generated by the accompanying audit.

## 3. A boundary on pursuing circulant marked traces

For any odd prime p, suppose a symmetric B over Fp admits a symmetric square root and every nonzero square primary factor has algebraic multiplicity per root divisible by p. If Bv=k^2 v, k nonzero, then B admits a symmetric square root A with Av=kv and trace zero. Orthogonally decompose the primary spaces using self-adjointness. On each square primary, select a residue-field square root mu of the scalar and lift it to a polynomial square root modulo the primary power, successively correcting the error by division by 2mu (a unit). This gives a symmetric root, choosing k on the marked scalar primary. Its trace is the multiplicity times the residue-field trace of mu, which vanishes mod p. On each nonsquare primary keep the existing symmetric root; its trace is zero because the two signs are interchanged by the quadratic conjugation. The zero primary root is nilpotent, hence has zero trace. The orthogonal direct sum proves the claim.

In particular a symmetric cyclic circulant B of order N divisible by p has this multiplicity property: write N=p^a m with p not dividing m; over an algebraic closure the local factor at each m-th root of unity has dimension p^a, and multiplication by the circulant polynomial has a single scalar on each such local factor. All eigenvalue multiplicities are therefore multiples of p. For a regular circulant with row sum k^2 and k nonzero mod p, degree marking and hollow trace (as a scalar trace, not individual zero diagonal entries) cannot obstruct beyond unmarked symmetric-root existence at that prime. This is a limitation of the method, not an exclusion of graph realizability. Noncyclic/irregular candidates, individual diagonal equations, or a different prime are necessary to go beyond that boundary.

## 4. Audit and scope

Exact modular Python regression: 194 C4-free atlas graphs, 179 irregular, primes 3,5,7; 590 primitive checks, 88 nontrivial Jordan sizes, 31 strictly strengthened sign intervals, 20 graph/prime pairs with strictly changed split-primary trace budgets, 1213 height checks, 30 explicit synthetic primitive checks (10 strict). The split-primary trace budget counts do not claim a full trace test when nonsplit square primaries also occur. Explicit irregular separation verifies both Gram factors and two modular roots. Repeat execution byte-identical. Source hashes and compiler status are recorded separately. Full graph extraction and quotient argument mathematical; the local Lean module formalizes key lifting, pairing and exact trace arithmetic. No external novelty or universal forbidden order asserted.
