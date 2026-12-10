# Scalable circulant separation at actual H2 orders (G23)

This extends binary_rank_profile.md from finite Gram candidates to unbounded-degree prescribed leaves for each fixed integral H2 offset c>=0. Preserve W103's rounded-cut attribution. This is not a universal missing-order theorem. No integer Gram factor is claimed.

## Theorem
Fix c>=0 integral. For all sufficiently large integer z, put k=4z^2+2, N the least integer congruent to 6 modulo 12 at least (k+c+1)^2, m=N/2 and r=N-1-k(k-1). Thus (k+c+1)^2<=N<(k+c+3)^2, k is even, m is odd divisible by 3, r=3 mod 4, r=O_c(k).

There exists a simple r-regular circulant leave L of order N for which the proposed Gram P=(k-1)I+J-L is positive definite, has square integer determinant, passes EVERY signed integer rounded norm test, and has an unconstrained binary square root, but cannot be the square of a hollow symmetric adjacency matrix with even degrees. In fact the GF(2) ranks of (P+I)^j for j=0,1,2,3 are N,N-2,N-4,N-4.

## Construction and rank obstruction

On Z/(2m) include generators m,2,-2. For a in {1,...,(m-1)/2} except 2, a bundle is {a,-a,m-a,m+a}. The bundles are disjoint and disjoint from the three fixed generators. Select b=(r-3)/4 bundles with an even number of indices not divisible by 3. This defines a simple undirected r-regular graph.

Over F2 identify circulants with multiplication in F2[X]/(X^N+1). Let H be the generator polynomial of L, J(X)=1+X+...+X^(N-1), M=P+I=H+J. Modulo X^m+1 every bundle and J cancel, leaving 1+X^2+X^(m-2); multiplying by X^2 gives (X^2+X+1)^2. As m is odd, X^m+1 is squarefree, and since 3 divides m the only common irreducible is F=X^2+X+1. At a primitive cubic root lambda, J and its derivative vanish because X^N+1=(X^m+1)^2 and lambda!=1. The antipodal generator contributes lambda^(-1) to H'(lambda); the fixed even pair contributes zero. A bundle has one even and one odd opposite pair, and the odd pair contributes lambda^(-1) if 3 does not divide a, otherwise zero. The selected parity makes M'(lambda)=lambda^(-1)!=0. Hence gcd(M,X^N+1)=F and gcd(M^j,X^N+1)=F^2 for j>=2. Nullity of multiplication by a polynomial modulo a modulus equals the degree of its gcd with the modulus (divide by the gcd and use coprimality). This proves the rank sequence.

The earlier parity-Krylov theorem applies at f(P)=P+I. Independently, if A is a hollow symmetric adjacency root with even degrees, T=A+I has T^2=M and T1=1. Every T^j has row sum 1 and diagonal 1: even powers use squared row entries in F2 and odd powers use v^T T v=sum v_i. Thus T^j(I+J)=T^j+J is alternating; I+J is invertible as N is even. Every rank(T^j) is even. Consecutive rank drops a_j are even and nonincreasing, by the induced surjections between successive image quotients. The observed first two drops of M require a1+a2=a3+a4=2, impossible for nonincreasing even a_j.

An unconstrained binary square root exists by binary_rank_profile.md section 4: P is hollow symmetric with P1=0 and N even. Every P power of positive exponent is alternating, and for nonzero lambda in a splitting field, (I+lambda^(-1)P)^j has diagonal and row sums 1; multiplying by I+J makes it alternating. Every primary rank drop is even, all rational elementary divisors occur with even multiplicity, and a rational canonical form diag(C,C) has square root [[0,C],[I,0]].

## Spectral existence

Choose b bundles uniformly without replacement from K=(m-3)/2 indices. For nonzero Fourier frequency j modulo N, a bundle contributes zero if j odd and 4 cos(2 pi j a/N) if j even. For even nonzero j the sum of cosines over a=1,...,(m-1)/2 is -1/2 (geometric series over m-th roots). Excluding a=2 gives absolute sum at most 3/2, so the expected selected sum has absolute value at most 6b/K. The fixed generators contribute at most 3 in absolute value.

Reveal b sampled indices one at a time. The conditional expectation of the final selected sum changes at each draw by at most 8: with R remaining population elements and s remaining draws including the current one, the change is (R-s)/(R-1) times the difference of the revealed value and the current mean (the R=1 case is deterministic). Values lie in [-4,4]. The bounded-difference martingale inequality gives probability at most 2 exp(-k^2/(512b)) of deviation at least k/2. Union over nonprincipal frequencies gives at most 2N exp(-k^2/(512b)), tending to zero for fixed c. Thus a selection exists with all nonprincipal eigenvalues of L bounded in absolute value by k/2+3+6b/K.

If parity of the selected nonmultiples of 3 fails, swap one selected nonmultiple of 3 for an unselected multiple of 3. The former exists by oddness, the latter for large k because b=O_c(k) and K=Theta(k^2). Every eigenvalue changes by at most 8. Therefore we can impose parity and still have all nonprincipal absolute eigenvalues at most 2k/3-1 for large k. This is an existence proof, not a claim that arbitrary random samples work.

P has principal eigenvalue k^2 and every other eigenvalue at least k/3. At j=m (odd), L has eigenvalue -1+2=1, so P has eigenvalue k-2=(2z)^2. The product of one P eigenvalue per remaining conjugate-index pair is a rational algebraic integer (the cyclotomic Galois action permutes the unordered pairs), hence integral. Thus det(P) is the square of k*(2z) times this integer.

## All signed integer rounded norm tests

General sufficient condition: let P be symmetric with diagonal k, binary offdiagonal entries, row sum k^2 and all eigenvalues on 1-perp at least k/3. Assume k>0, 3N(k+3)<=4k^3 and N>=k^2. Then for every integer w, w^T P w >= R_N(T), where T=k sum(w) and R_N(T) is the minimum squared norm of an integer length-N vector with sum T.

Write V=sum(w_i-mean(w))^2. The centered Gram energy is at least kV/3, and the balanced integral target has centered variance N theta(1-theta)<=N/4, theta the fractional part of T/N. If V>=3N/(4k), done. Otherwise shift w by an integer constant so its absolute mean mu<=1/2; neither centered energy changes. Put S=abs(sum w_i)=N mu and M=sum abs(w_i). Integrality gives M<=sum w_i^2=V+S^2/N and M>=S. Thus V>=N mu(1-mu)>=S/2, so
 M <= V+4V^2/N < 3N/(4k)+9N/(4k^2) <= k.
The last inequality is exactly the size condition. If p,n are the positive and negative absolute masses, p,n<k. Binary offdiagonal entries give w^T P w >= k(p+n)-2pn >= k abs(p-n), since the final difference is 2n(k-p) if p>=n and 2p(k-n) otherwise. Also abs(T)=k abs(p-n)<k^2<=N, so R_N(T)=abs(T). Shifting back adds the same amount to both sides by the row-sum identity and translation of the balanced integral vector by k times the shift. This proves the assertion, including signed weights and all W103 rounded indicator cuts.

Our circulants satisfy these hypotheses for sufficiently large k for each c. No integer Gram factor, simultaneous vector compatibility or actual graph is inferred. The five auxiliary statements in CirculantRankGap.lean cover the scalar signed comparison, not the complete proof. No comprehensive external novelty claim.

## Scope
Analytically scalable prescribed leaves at actual H2 orders survive PSD, square determinant, every signed one-vector lattice norm/sum test and unconstrained binary root existence but fail hollow symmetric root feasibility. This does not exclude all possible leaves at any order or settle irregular witnesses. The canonical prize root remains open.
