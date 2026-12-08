# Actual equal-distance collision amplification in coupled square cosets

Research only. Continuation of generation 69's COUPLED-SQUARE-COSETS.md at 8fefc2999a426ed3d0b4186fe225d0bc6f256743. No claim of a solution of the balanced root.

## Setup
Use the exact same squarefree Gaussian model: q is a product of odd split primes; each strict ternary word has Gaussian divisor L (at a wildcard retain both factors, otherwise retain the factor opposite its omitted sign). All points z satisfy z = q C mod L_z^2 and |z| <= rho q, with 0<rho<1/2. Points are distinct and nonzero. Let O(x,y) be their opposite nonzero signs and U(x,y) their common wildcard positions; P(S) is the product of rational primes in S. Write P_xy=P(O(x,y)), Q_xy=P(U(x,y)). The preceding theorem says N(x-y) is coprime to p exactly for p in O, and gcd(L_x,L_y)^2 divides x-y with modulus q Q_xy/P_xy.

## Collision amplification (actual distances, not just fingerprints)
Suppose distinct b,c are on the same circle about a, radius R>0. Equality of actual squared distances implies O(a,b)=O(a,c)=S. Also O(b,c) is contained in the wildcard set F_a (preceding fingerprint argument). Put P=P(S), G=gcd(L_b,L_c).

At each p in S, b,c have the SAME nonzero sign opposite to a. Let gamma be the Gaussian prime retained by b,c over p. Then gamma^2 divides b-c and gamma does not divide c-a. With d=b-c, the exact equal-norm identity in Z[i] is
  0 = N(b-a)-N(c-a) = d conjugate(b-a) + (c-a) conjugate(d).
The first summand is divisible by gamma^2. Euclid's lemma (Gaussian primes, repeated twice) gives gamma^2 | conjugate(d). Hence conjugate(gamma)^2 | d. The factors so obtained are pairwise coprime and disjoint from G: at p in S, G contains gamma but not conjugate(gamma). Multiplying them with G^2 yields an ideal divisor of d with modulus
  q Q_bc P/P_bc.
Equivalently the positive integer (q Q_bc P/P_bc)^2 divides N(b-c). In particular, using |b-c| <= min(2R,2rho q),
  P_bc/Q_bc >= q P/min(2R,2rho q) >= P/(2rho).                 (1)
Thus if P>2rho P(F_a), the label is unique at a, even with arbitrarily many wildcards. The more precise radius test q P>min(2R,2rho q) P(F_a) is also valid. For a singleton fiber, there is no collision to constrain; the implication assumes distinct b,c.

## Weighted Plotkin bound for each actual label
Set W=sum_{p in F_a} log p, T=log(q P/min(2R,2rho q))>0. For a fiber of M>=2 points b, every unordered pair has
  sum_{p in O(b,c)} log p - sum_{p in U(b,c)} log p >= T.
Discard the nonpositive wildcard terms, and use O(b,c) subset F_a. At p in F_a, the number of unordered conflicting pairs is n_+ n_- <= M^2/4, irrespective of wildcard populations. Sum the inequality over all pairs:
  M(M-1) T/2 <= M^2 W/4.
If 2T>W, then
  M <= 2T/(2T-W).
This holds for M=1 too. E.g. if T >= (1/2+delta)W, W>0 and delta>0, M <= 1+1/(2delta). A convenient pin certificate: the number of opposite points with T >= (1/2+delta)W is at most (1+1/(2delta))K, where K is the complete actual palette. (Every fiber has fixed P and R.) Thus for little-o, for each pin and each fixed delta>0 the fraction of such high-weight/radius points must tend to zero. If W=0 the original completion argument already gives uniqueness.

## Equal-label rectangle exclusion
There cannot be four distinct points a,a',b,b' with all four mixed distances equal. For such a rectangle in the label graph, all cross fingerprints are one S. Every prime in O(a,a') must be a wildcard at BOTH b and b', since both pins have identical fingerprints to a,a'; analogously every prime in O(b,b') is a common wildcard of a,a'. Therefore Q_bb' >= P_aa' and Q_aa' >= P_bb'. Apply (1) twice:
  P_bb' >= Q_bb' P/(2rho) >= P_aa' P/(2rho),
  P_aa' >= Q_aa' P/(2rho) >= P_bb' P/(2rho).
Multiplication contradicts P/(2rho)>1. No nondegenerate geometry assumptions beyond distinct points and the exact coset hypotheses. This is C4-freeness of every single actual distance graph, not the same as C4-freeness of a fingerprint graph. It does not improve the general planar n/log n lower bound by itself.

## Audit
The Gaussian proof uses the exact norm identity and unique factorization; it does not infer an actual collision from equal fingerprints. The two augmented factors are disjoint at each p in S precisely because b,c omit the SAME factor there. The bound remains valid for any correlated masks, any separated prime blocks, any sizes, and variable wildcard counts. Logs are of positive integers; P>=1 and 2rho<1. No upper-envelope count is used as a palette. The elementary Lean interfaces are intentionally separate from the aggregate checker and uncompiled. Independent exact experiments will test actual collisions rather than only vacuous implications.
