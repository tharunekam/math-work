# Diameter-localized pinned collision energy (research only)

The exact balanced root remains open. This extends generations 76–78 to compact masks at arbitrary locations, without a radial norm budget. Let q be an odd squarefree product of split primes. Let a and the distinct points of a finite opposite mask B be Gaussian integers, all satisfying q | N(z); the point 0 is allowed. Put Z = gcd(q, Re(a), Im(a)), D = diam(B) (zero for an empty or singleton mask), X = D^2/q. For a rational divisor d | q, let E_a(d) count ORDERED distinct equal-distance pairs b,c in B whose coordinates are both divisible by d. Write H_j=sum_{i=1}^j 1/i, H_0=0, L_F=floor(sqrt(F X)). Then

 E_a(d) <= (16 X/d^2) 2^omega(Z) sum_{F|Z} F H_{L_F}(1+H_{floor(L_F/d)}).     (1)

In particular this depends on the physical diameter of the opposing mask, not on its position, radial norm maximum, or the norm of the pin. It is a bound on genuine equal-distance pairs. For B contained in the previous disk N(b)<=qT, D<=2sqrt(qT) recovers the earlier bound. No claim is made for arbitrary translated masks without the common norm congruence.

Proof. For an actual collision take b-c=g v with g>0 rational integer and v rationally primitive, M=N(v), h=a dot v. Partition q=EFG according to p|M,h (E), p|h but p not dividing M (F), and p not dividing h (G). The collision identity 2 b dot v = 2h+gM and N(b)=N(c)=0 mod p imply G|g. For p|F the isotropic vector a orthogonal to anisotropic v is zero, hence F|Z. For p|E, v is nonzero isotropic and a,b,c lie on its isotropic line: the collision identity gives b dot v=0 and c=b-gv. Thus a,b,c,v share an oriented Gaussian divisor alpha of norm E. For fixed F,G there are at most 2^omega(Z) choices of alpha up to units, since the orientation is forced by a unless a is zero modulo p. This holds for a=0 too, with Z=q.

Normalize A=a/alpha, w=b/alpha, v'=v/alpha, k=g/G. Then v' is rationally primitive, and

 2 w dot v'=2 A dot v'+Gk N(v'),
 k |v'| <= D/(G sqrt(E)) = sqrt(F X/G) = R.

The latter follows solely from |b-c|<=D. For each F,G,alpha,v',k, the integer line solutions are w=w0+t i v', t integral. The range of t realized by B/alpha has length at most D/(sqrt(E)|v'|), irrespective of disconnectedness, translation, or the radial norms. At p|G the line offset is nonzero, so the two isotropic lines constrain t to at most two residue classes mod p.

If d divides b,c rationally, then d|g and gcd(d,G)=1 (otherwise b=0 mod p and the collision identity contradicts h nonzero). Thus d|k. At p|d,F, alpha is invertible and w=0 mod p constrains t to at most one class. At p|d,E, if pi|alpha above p, then pi_bar|w because p|b; pi_bar does not divide v', since otherwise p would divide v. Thus t is again constrained to at most one class. CRT gives at most 2^omega(G) classes modulo dG. Each has at most 1+R/(d|v'|) integer parameters, using the diameter interval above. Actual ordered pairs uniquely determine b and its directed difference.

In shell j=max(|Re v'|,|Im v'|) there are at most 8j vectors and at most R/(dj) positive multiples k of d. Only j<=L=floor(R/d) occur. The total for fixed F,G,alpha is at most

 2^omega(G) sum_{j=1}^L 8j R/(dj) (1+R/(dj))
 <= 8 R^2/d^2 * 2^omega(G) (1+H_L).

If L=0 the contribution is zero. Otherwise G<=FX. Sum over G using
 sum_{G<=FX, G squarefree split} 2^omega(G)/G <= (1/4) sum_{0<N(z)<=FX} 1/N(z) <= 2 H_{floor(sqrt(FX))},
by the four units and unique factorization of Gaussian integers, then square shells. Sum over F|Z and the alpha bound. This proves (1), including q=1 and D=0. Counting line parameters by their span is valid even if intermediate integer points are absent; this is an upper count, not a construction.

Consequences. For ANY subset B' of the opposite color, with size s and diameter D', let M_a(X') denote the right side of (1) for d=1, X'=(D')^2/q. For the complete actual palette K, Cauchy–Schwarz gives s^2<=K(s+M_a(X')), hence s<=K+sqrt(K M_a(X')). Thus every sufficiently populated local cluster must pay its own physical-diameter budget, even if the whole configuration has an arbitrarily high radial budget. If one pin is q-primitive (Z=1), then M_a(X')=16 X' H_floor(sqrt(X')) (1+H_floor(sqrt(X'))). For balanced masks with K=o(n/sqrt(log n)), applying this to all n opposing points forces X=omega(n/(log n)^(3/2)) whenever such a pin exists. Proof: otherwise a bounded normalized subsequence has X=O(n/(log n)^(3/2)), so M=O(n sqrt(log n)) there, contradicting n^2/K-n=omega(n sqrt(log n)). More generally in a family with Z<=n^beta+o(1) at a pin and X<=n^gamma+o(1) (fixed nonnegative beta,gamma), (1) is <=n^(beta+gamma+o(1)) using tau(Z), 2^omega(Z)=n^o(1) and sum_{F|Z}F<=Z tau(Z). A sublinear palette requires beta+gamma>=1. This is a local diameter restriction independent of origin radius.

The shared-divisor tail bound E_a(gcd(Z_b,Z_c)>=L)<=M_a(X)/(L-1) for integer L>=2 follows exactly as in generation 77. It also holds inside any local subset. The fixed-proportion criterion remains unchanged; for size n opposing a pin on the smaller side, K<=epsilon*n/(H sqrt(log n)) requires E_a>=H n sqrt(log n)/epsilon - n.

Review status: ordinary mathematical derivation, no historical novelty claim. The shell bound counts both direction signs; line parameter step is primitive after alpha division. Diameter enters twice (difference and line span), not the distance to the origin. The elementary Lean interface records only the normalization and energy transfer; the Gaussian counting argument is not kernel checked. No root solution or publication eligibility is claimed.
