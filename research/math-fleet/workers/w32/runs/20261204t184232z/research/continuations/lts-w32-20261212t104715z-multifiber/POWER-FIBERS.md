# Growing exact far-circle fibers, and why clean-buffer amplification fails

Let gamma be any primitive Gaussian product of distinct odd split primes, D=N(gamma)>1. Put eta=1+2iD and z0=gamma-i bar(gamma). For integer k>=1 define

z_j=z0 eta^j bar(eta)^(k-j),  c_j=(gamma-z_j)/bar(gamma), 0<=j<=k.

Since eta and its conjugate equal 1 modulo 2D, each z_j is congruent to z0 modulo 2D. Thus c_j is Gaussian integral and congruent to i modulo 2. Each normalized actual distance N(gamma-bar(gamma)c_j)=N(z0) N(eta)^k is exactly equal. The z_j are distinct: eta/bar(eta) is a rational complex number of unit norm which is not a root of unity (the only roots of unity in Q(i) are ±1,±i, and real and imaginary components of eta are nonzero and unequal). The c_j are also distinct and nonzero. At most one unordered pair of the c_j can be antipodal, because a point and its negative on the same circle with nonzero center must lie on the perpendicular diameter line. Discard at most one point; m>=k remain.

Take A0={±gamma} union {±(-i bar(gamma)c_j)}, B0=iA0. The sets are disjoint by common nonzero parity modulo 2 and rotation. Within A0 no target equals a pin, since gamma/bar(gamma) is not Gaussian integral. Thus n0=2(m+1) and the selected pin in A0 sees m distinct targets of the same distance; by rotating and negating the configuration the same holds in B0. This gives genuinely growing bilateral pinned multiplicities, not merely a pairwise congruence certificate.

For buffer split primes p outside D with p>R^2=max(1,N(c_j)), choose one Gaussian factor above each, and let beta range over all orientation products. Form A=union beta*A0, B=iA. The buffer factors distinguish different beta because all local bases have norm <p. Same parity and rotation keep the colors disjoint. Let g be buffer rank, Q=D product p. The actual raw radius squared is Q R^2<Q^2. Every beta transports the same exact m-point distance fiber, and the selected labels are equal across beta. Arbitrarily many widely separated buffer blocks with growing sum(log(p)/p) are allowed: the split-prime weighted mass diverges (PNT in progression 1 mod 4); any finite initial exclusion still leaves divergent mass. D itself can be chosen to contain arbitrarily many separated split primes too. These are real coordinate constructions, not merely modular palette counts.

## Global failure theorem
At a fixed center pin with buffer beta0, for every buffer word beta, its exact differing buffer coordinates are recovered from the prime divisibility of the actual label, because every endpoint base norm is <p. Hence the actual pinned palettes of distinct beta are disjoint. For beta!=beta0 at least one mismatch prime is >R^2 and active. The same-tag determinant theorem applies with D0>=p, forcing at most two targets at any one label inside each of the two local tags (the two pin points and the other m pairs). Thus at most four targets per label in that beta and at least 2(m+1)/4 labels. Sum over the 2^g-1 other beta. Since n=2(m+1)2^g,

K >= n(1-2^(-g))/4.

This rules out this entire clean-buffer amplification, even while m->infinity, subperiod radius and divergent weighted mass all hold. It is not a root lower bound outside this family. To evade it the buffer primes must interact with nonclean bases, rather than being placed beyond the physical local base norm.

## Exact bounded experiment
power-fibers.js uses Gaussian integer powers and exact BigInt arithmetic, a deterministic 64-bit Miller-Rabin primality test (bases 2,325,9375,28178,450775,9780504,1795265022), and bounded search for finite buffer primes of the form a^2+1. No infinitude of primes of that special form is assumed; the infinite construction uses arbitrary split primes. All complete mixed pairs enumerated; buffer supports at the first pin, actual capacity across other buffer words and lower bound checked. Matched control conjugates the local c_j, preserving norms, parity, cardinality and antipodal symmetry. Same-worker source review; separate replay of this extension pending. No root proof; prior 844-declaration checker run is research-only and in progress.
