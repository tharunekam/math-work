# Nonassociate norm transport in the rational-divisor orientation model

Research only; no balanced little-o certificate. The exact source model is A_h(x)=U_h(x+i), B=Qz, where U_h is a canonical choice of one Gaussian factor at every distinct odd split prime of squarefree Q, N(U_h)=Q, and x is even and congruent to minus the selected split root at every prime. The normalized attained label is N(w_h)=N(A_h-B)/Q, with w_h=x+i-conj(U_h)z. We work with actual coordinates, not a congruence upper envelope.

## Complementary projection and divisor equation

For distinct orientations h,g let D be the product of selected factors at differing slots, C the product at matching slots. U_h=CD, U_g=C conj(D), D=a+ib, E=N(D), M=N(C), Q=ME. Set alpha=Re(conj(C)z), beta=Im(conj(C)z). The two residuals are
  (x-a alpha-b beta, 1-a beta+b alpha)
  (y-a alpha+b beta, 1-a beta-b alpha).
Equality of their norms is exactly
  (x-y-2b beta)(x+y-2a alpha) = -4b alpha(1-a beta).     (1)

At every p|E the two roots force b x=a and b y=-a mod p, and a²+b²=0. Neither a nor b is zero mod p (otherwise p²|N(D)). Substituting into (1) after multiplication by b gives 8 b² alpha=0 mod p. Since p is odd, E|alpha. This uses actual equality, not just a fingerprint. If z is a rational M0 multiple, M0|alpha and lcm(M0,E)|alpha. If alpha=0 then the perpendicular coordinates agree, so equality of norms forces the real coordinates equal or opposite. Thus any equality with residuals in different dihedral orbits has alpha nonzero. By the identity alpha²+beta²=M N(z),
  N(z) >= lcm(M0,E)²/M.                                 (2)
In particular for full complementary pairs outside a rational divisor M0=M, E=Q/M,
  |z|/Q >= 1/sqrt(M).                                    (3)
For the actual raw B radius relative to Q² this is the same lower bound. It applies to any real/complex integral pin quotient of the indicated support, with arbitrary finite scalar masks; it does not claim all norm collisions are outside the bound.

At fixed z in the zero-one-sided model (exact rational support M0, norm z coprime to Q/M0), let E_g=E/gcd(E,M0). If two matching products C,C' are eligible for the same differing prime set E, both dot products with z vanish mod E_g. At each p|E_g, z is nonzero mod p, hence det(C,C')=0 mod p. Thus E_g divides det(C,C'), whose absolute value is at most M by Cauchy-Schwarz. If E_g>M, determinant zero, and C,C' are collinear with equal norm: C'=±C. Unique Gaussian factorization then fixes their canonical matching choices. So at each pin and each differing prime set satisfying E/gcd(E,M0)>Q/E, there is at most one matching orientation product; all such actual collisions are concentrated in its complementary subcube. This is not a bound on all prime-difference sets or on the complete palette. In particular E=Q/M0 with E>M0 gives concentration at one C.

For full-complement pairs with M=M0 and even scalar schedules, define alpha=ME ell. The first factor of (1) is divisible by 2M (matching roots, rational support), the second by 2E (opposite roots, E|alpha). Write them as 2M j,2E k. Then
  j k = -b ell(1-a beta),                                  (4)
  M j = a/b-b beta (mod E),
  E k = r_h (mod M),
where r_h denotes the selected scalar residue. Conversely for integer factors satisfying (4) the reconstruction
  x=a alpha+b beta+M j+E k,
  y=a alpha-b beta-M j+E k
gives equal actual normalized norms; verify the two even scalar congruences, physical cap, and distinct dihedral orbits. For nonassociate collisions ell≠0; M>1 implies M|beta so 1-a beta≠0. Also b≠0 since E is a nontrivial squarefree norm. At a fixed pin and fixed complementary axis pair, each signed divisor j of the nonzero RHS determines k and thus x,y uniquely. At most 2 tau(|b ell(1-a beta)|) such scalar pairs occur. Necessary congruences do not count attained labels.

## Finite constructions and exact replay

The search uses R=5,S=13,T in a set of split buffer primes, Q=RST, L=3, n=24. Both colors are disjoint full equal quotas. Pin z=M0 w with M0=R or S; outside M0 every split component is a unit. For selected complementary pairs choose w solving dot(C,w)=E ell with nonzero ell, enumerate bounded representatives along perpendicular C, then either search scalar squares (nonassociate-search.js) or enumerate signed divisors of (4) (divisor-search.js). Reject every candidate failing the exact root congruences, parity, radius, and nonassociate test (sorted absolute coordinates of residuals differ). Choose disjoint pairs of axes, set scalar bases and use step 2Q; fill the other B slots with real quotients divisible by their own scale and units outside. Every mixed edge is counted including fillers. Control shifts the first scalar schedule in each selected pair by ±2QL within the same cap; nine of ten constructions have exactly the same measured max squared radius as controls. The T=109 divisor construction has a larger actual radius than its control, so it is not a same-radius improvement.

The square search uses a total cap of 250000 tested x values per buffer and reaches only R, not S. The signed-divisor search treats both scales and samples bounded lattice representatives with deterministic step. It is not exhaustive over all w, all primes or all masks. There are 10 positive configurations across both searches; all have gcd-one normalized complete spectra, raw radius<Q², and zero one-sided prime mass. The divisor search at T=193 selects one pair at each scale. Best attained palettes 558 vs 574 at T=149,173 (same actual max radius). All 25 selected mixed pin-pair matches use different dihedral residual orbits. The separate arithmetic replay reconstructs Gaussian factors, CRT scalars and actual coordinates independently from the recorded masks, verifies raw norm and integral residual identities, every selected factor equation, radius, primitive gcd, disjointness, full mixed labels and multiplicities. It checks 11520 complete mixed edges, 25 nonassociate pairs, 960 concentration checks, 720 quotient support checks and 240 CRT axis checks. There are 43 cross-pin repeated labels across the ten constructed configurations, not necessarily all nonconjugate. No extra pinned equal-norm pair beyond the designated 25 was found.

The replay is a separate implementation by the same worker, not external review. The experiments use fixed small blocks and finite mass; they establish genuine positive nonassociate norm reuse but no growing palette compression, and are not a root proof. The cap theorem (2) and determinant concentration are ordinary mathematical arguments with elementary Lean interfaces staged separately. Preserve the epsilon/H certificate requirement; no publication or official checker.
