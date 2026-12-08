# Pinned collision-energy bound in squarefree split norm disks

Research only; exact balanced root remains open. New continuation of generation 75's COMMON-IDEAL.md and COMMON-IDEAL-PARITY.md. No orientation assignment, no assumptions on masks, no asymptotic upper bound on actual palettes.

Let q be an odd squarefree product of split primes (q=1 allowed), T>=1, S={z in Z[i]: 0<N(z)<=qT, q|N(z)}. Fix a in S, let U=N(a)/q, Z=product of p|q for which a=0 modulo p, and let B be any opposite mask of n distinct points in S. Let E_a count ORDERED pairs (b,c) in B^2 with b!=c and N(a-b)=N(a-c). Write H_j=sum_{i=1}^j 1/i and L_F=floor(2 sqrt(FT)). Then

 E_a <= 64 * 2^omega(Z) * T * sum_{F|Z} F H_{L_F}(1+H_{L_F}).     (1)

Consequently E_a=O(T U^(3/2)(1+log U)(1+log(TU))^2) with absolute constant, uniformly in q and masks. For a unit pin, E_a <=64 T H_floor(2sqrt T)(1+H_floor(2sqrt T)) = O(T log^2(2T)). For K the COMPLETE actual cross palette, Cauchy-Schwarz gives

 n^2 <= K (n+E_a).

In a balanced root-witness family with K=o(n/sqrt(log n)), this requires T log^2(2T)=omega(n sqrt(log n)) if there is a unit pin, and T^(5/2) log^3(2T)=omega(n sqrt(log n)) without one. In particular T=omega(n/(log n)^(3/2)) with a unit pin, and T=omega(n^(2/5)/log n) generally. To justify the latter two statements, if either normalized budget stays bounded on a subsequence then T<=n eventually there, so its logarithm is O(log n), contradicting the preceding necessary inequalities. For m=floor(n/H) fixed-positive proportion, the same pin inequality applies on the smaller side; a certificate K<=epsilon*n/(H sqrt(log n)) requires E_a>=H n sqrt(log n)/epsilon - n. These are restricted-model necessary conditions, not root solutions.

Proof. For a collision write b-c=g d with g>0 rational integer coordinate gcd and primitive Gaussian d. Set M=N(d), h=a dot d, and partition q=EFG as in the earlier theorem: E primes dividing both M,h; F primes dividing h but not M; G primes not dividing h. Then F|Z, G|g and there is a Gaussian alpha of norm E dividing a,b,c,d. The factor over each p in E is the one dictated by d (nonzero isotropic); when a is nonzero modulo p it is forced by a, otherwise either of two. Hence for fixed F,G there are at most 2^omega(Z) possible alpha up to units; fix canonical associates. This includes q=1 and h=0.

Put A=a/alpha, w=b/alpha, d'=d/alpha, k=g/G. The Gaussian integer d' is primitive: a rational prime dividing both coordinates of d' would divide both coordinates of d. Also k>=1, c/alpha=w-Gk d', and
 N(k d') <= 4FT/G, N(w)<=FGT.
The collision equation reduces to
 2 w dot d' = 2 A dot d' + Gk N(d').                            (2)
At each p|G, alpha is invertible mod p since p∤E; N(alpha)*(A dot d')=h is nonzero mod p. Thus (2) modulo p is a line NOT through the origin. The condition p|N(w) restricts w to the two isotropic lines through the origin, and each intersects (2) in at most one point. In particular there are at most two residue classes of the integer line parameter modulo p. Justification: if (2) has integer solutions, all are w0+t*(-Im d',Re d') with t integer by primitivity, and this step is nonzero modulo p. By CRT, at most 2^omega(G) residue classes modulo G occur (one for G=1). The interval of t in the disk N(w)<=FGT has length at most 2 sqrt(FGT)/|d'|. Each residue class contributes at most 1+2 sqrt(FGT)/(G |d'|) integer parameters. This is only an upper count; it includes possible invalid c and wrong exact E,F,G classifications.

Let R=2sqrt(FT/G), L=floor R. For fixed F,G,alpha, sum over all primitive nonzero d' and k with k|d'|<=R. With j=max(|Re d'|,|Im d'|), each square shell has at most 8j candidates (dropping primitivity for upper bound), k has at most R/j choices, and |d'|>=j. Thus the ordered collision count is at most
 2^omega(G) sum_{j=1}^L 8j (R/j) (1+2sqrt(FGT)/(G j))
 <= 32 FT/G * 2^omega(G) (1+H_L).
For L=0 there are no differences. Since k>=1 and d' nonzero, G<=4FT; L<=L_F. Count all F|Z, G|q/F with G<=4FT and at most 2^omega(Z) alpha. The crucial elementary reciprocal sum is
 sum_{G<=4FT, G squarefree split} 2^omega(G)/G
 <= (1/4) sum_{0<N(z)<=4FT} 1/N(z)
 <= 2 H_{L_F}.
Indeed each such G has exactly 4*2^omega(G) Gaussian representations by unique factorization (including 1); grouping all lattice vectors by their max-coordinate shell j gives at most 8j terms, each <=1/j^2. This proves (1).

Finally Z|U, 2^omega(Z)<=sqrt Z because primes >=5, sum_{F|Z}F=Z sum_{d|Z}1/d<=Z(1+log Z). For multiplicities r_l at a, sum r_l=n and sum r_l^2=n+E_a; Cauchy-Schwarz over at most K labels proves the claimed bound. The argument counts actual equal-label pairs from a subset of a norm disk, not necessary-condition edges as realized collisions.

Review notes: F and G are not assumed fixed across pairs. The primitive direction after division by alpha remains rationally primitive, crucial for the line parameter. At p|G, the nonzero offset excludes the degenerate entire isotropic line even if the direction is isotropic. The factor G in the line count is essential; dropping it gives a much weaker polynomial bound. Ordered differences uniquely determine c after b, so no factor two or unordered ambiguity. The reciprocal bound uses only ordinary Gaussian unique factorization and square shells, no distribution of primes. Bounds overcount, and do not assert sharpness. Same-worker mathematical derivation, no external human review or new Lean compilation.
