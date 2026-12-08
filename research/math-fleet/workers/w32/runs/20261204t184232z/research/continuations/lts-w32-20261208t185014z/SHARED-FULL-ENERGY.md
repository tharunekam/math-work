# Full-slot shared-divisor collision suppression (research only)

Exact target Erdos661.erdos_661 remains open. This strengthens generation 76's PINNED-ENERGY.md for actual collision pairs with a prescribed common rational full-slot divisor.

Let q be an odd squarefree product of split primes, T>=1, S={z in Z[i]:0<N(z)<=qT, q|N(z)}. Fix a in S, let Z=gcd(q,Re(a),Im(a)), and let B be any opposite mask in S. For d|q define B_d={b in B:d|Re(b),d|Im(b)}. Write E_a(d) for the number of ordered distinct b,c in B_d with N(a-b)=N(a-c). Put H_j=sum_{i=1}^j 1/i, H_0=0 and L_F=floor(2 sqrt(FT)). Then

 E_a(d) <= (64/d^2) * 2^omega(Z) * T * sum_{F|Z} F H_{L_F}(1+H_{floor(L_F/d)}).       (1)

In particular E_a(d)<=M_a/d^2, where M_a is the generation 76 uniform energy bound (d=1). This is uniform in q and holds whether or not a is full at the primes of d. For the actual complete palette K and n_d=|B_d|,

 n_d^2 <= K(n_d+M_a/d^2).                                                          (2)

Proof. Use the previous primitive direction notation b-c=g v (g>0, v rationally primitive), M=N(v), h=a dot v. Partition q=EFG, with E primes dividing M,h, F primes dividing h but not M, G primes not dividing h. As in the earlier proof F|Z, G|g; choose canonical alpha of norm E dividing a,b,c,v. For fixed F,G the number of choices alpha is <=2^omega(Z). Let A=a/alpha, w=b/alpha, v'=v/alpha, k=g/G. The rational primitivity of v' follows from that of v. The collision equation is

 2 w dot v' = 2 A dot v' + G k N(v'),
 N(k v')<=4FT/G, N(w)<=FGT.

Since b,c are rationally divisible by d, d|g. Also gcd(d,G)=1: if p|d,G then b=0 mod p, g=0 mod p, and the original identity 2 b dot v=2h+gM contradicts p not dividing h (p odd). Thus d|k. Set R=2 sqrt(FT/G). For a nonzero direction v' the integer line solutions are w=w0+t i v', t in Z. The allowed real parameter interval in the disk has length <=2sqrt(FGT)/|v'|. At p|G, at most two residue classes of t are available as in PINNED-ENERGY.md.

At p|d,F, alpha is invertible mod p; b=0 mod p forces w=0 mod p, so at most one residue t mod p because v' is primitive. At p|d,E, write p=pi*pi_bar, pi|alpha. Since p|b, pi_bar|w. The Gaussian direction v' is not divisible by pi_bar: otherwise p|v=alpha v', contrary to primitive v. Therefore i v' is nonzero in Z[i]/(pi_bar) = F_p and the congruence w0+t i v'=0 there admits exactly one t mod p. (It need not satisfy the other constraints.) There are no other p|d. CRT on coprime d and G gives at most 2^omega(G) residue classes of t modulo dG. Thus the line count is <=2^omega(G)(1+R/(d |v'|)).

With j=max(|Re v'|,|Im v'|), at most 8j directions lie in shell j, and k is a positive multiple of d with k<=R/j, so at most R/(d j) choices. Only j<=L=floor(R/d) occur. Summing gives at most

 2^omega(G) * sum_{j=1}^L 8j (R/(d j)) (1+R/(d j))
 <= (32FT/(G d^2))*2^omega(G)*(1+H_L).

If L=0 the count is zero. Sum over F|Z, G<=4FT, G squarefree split, and alpha. Use the same elementary Gaussian reciprocal estimate sum_G 2^omega(G)/G <=2 H_{L_F}. Since L<=floor(L_F/d), (1) follows. The ordered pair is determined by b and its directed difference; the upper count includes invalid candidates but all genuine pairs. Cauchy-Schwarz proves (2).

Tail consequence: let Z_b=gcd(q,Re(b),Im(b)). For integer D>=2, count only actual collision pairs with gcd(Z_b,Z_c)>=D. Each such pair belongs to B_d^2 for d=gcd(Z_b,Z_c), so summing (1) over all d|q, d>=D gives at most M_a/(D-1), by the integral comparison sum_{d>=D}1/d^2<=1/(D-1). This avoids requiring a fixed common full prime across the whole mask. If M_a=O(n^{1+o(1)}) in the near-square-root budget regime T=n^{1/2+o(1)} (Z<=T), then for every fixed delta>0 only o(n) ordered collisions at any pin have gcd(Z_b,Z_c)>=n^delta. In a hypothetical sublinear palette family the total ordered collisions are omega(n), so almost all genuine collisions must connect points with small common full product, despite each point individually having Z_b>=n^{1/2-o(1)}. The statement is a necessary condition only, not a palette upper bound.

A second corollary in the same budget regime: for any d>=n^delta, E_a(d)=o(n), uniformly. Hence n_d <= K+sqrt(K E_a(d)), by (2) and elementary quadratic inequality. In particular K=o(n) implies every large-divisor submask has o(n) points. This closes the route with finitely many full-divisor types of polynomial size, even if their union has no common full prime. It does not close masks using many different full-slot types.

Review: d is a positive rational integer, while v is the primitive Gaussian direction; these are different. The step mod pi_bar is nonzero even when v' is divisible by pi; this uses rational primitivity of v, not a coprimality assumption on multipliers. The line modulus dG and the multiple-of-d restriction on k supply two separate factors d. d=1 recovers the previous proof. No new kernel check or root solution is claimed.
