# Long progression sieve: dimension-free dense-mask obstruction

Research only. Generation 166. This is a stronger and simpler formulation of DENSE-MASK-FOURIER-SIEVE.md. It eliminates the difference-word multiplicity argument and the four-dimensional large sieve. No full Lean proof or root acceptance.

## Theorem

Let L tend to infinity through integers. For each L let w in Z[i] be a nonzero step such that no rational split prime divides both its coordinates. Let T be a nonempty finite index set and z_t in Z[i] arbitrary offsets. Suppose the ambient point set

    W = { z_t + x w : t in T, 0 <= x < L }

has all these |T|L points distinct, and that every squared distance between ambient points is <=L^C for a fixed C. Put N=|W|=|T|L. For any two disjoint masks A,B contained in W with |A|,|B|>=cN for fixed c>0,

    |Delta(A,B)| >= k(c,C) N/sqrt(log L)
                    >= k(c,C) N/sqrt(log N).

The bound is uniform in all offsets, number of progressions, their positions and lengths (equal L in this version), and eligible steps. It applies to any dimension of word lifts, including arbitrarily anisotropic boxes with one long coordinate having such a step. The norm-height assumption is important: since the number of Gaussian points within the diameter is O(L^C), log N and log L are comparable up to constants. The conclusion is about actual attained mixed distances, including all cross-progression pairs.

## Proof

Choose p0 large in terms of c, epsilon>0 small in terms of c, D=floor(sqrt(L)), s large and fixed in terms of epsilon, Y=D^(1/s). For each split rational prime p choose one Gaussian prime pi_p above p which does not divide w. This is possible because otherwise p=pi_p*conj(pi_p) up to unit would divide w. Let M be the product of split p in (p0,Y]. By CRT the reduction maps Z[i] to Z/MZ (one split component per p), and w is invertible there. Normalize by w to obtain an additive map psi:Z[i]->Z/MZ with psi(w)=1 and pi_p|v iff psi(v)=0 mod p. Consequently psi(z_t+xw)=b_t+x modulo M, with b_t fixed by the actual offsets.

Let F(r)=1_{gcd(r,M)=1}, and use the pointwise lower and upper beta-sieve approximants F^-(r),F^+(r) of level D supported on divisors d|M,d<=D as in the preceding note. With normalized Fourier coefficients on Z/MZ and V=prod_{p|M}(1-1/p), the fundamental lemma gives

    F^-<=F<=F^+, hat F^-(0)>=(1-epsilon)V,
    hat F^+(0)<=(1+epsilon)V.

The CRT factorization of F gives |hat F(theta)|<=V/(p0-1) at every nonzero frequency. Since F-F^- is nonnegative with average <=epsilon V, we have |hat F^-(theta)|<=V(epsilon+1/(p0-1)) there. Fourier support of F^- consists of fractions with reduced denominators at most D, because each summand 1_{d|r} has Fourier support denominator dividing d. The support is circularly 1/D^2-separated, including zero.

For U subset W, write U_t={x:z_t+xw in U}; uniqueness of representation is used. Its exponential sum in the normalized quotient is

    S_U(theta)=sum_{t in T} exp(2pi i theta b_t)
                         sum_{x in U_t} exp(2pi i theta x).

Cauchy-Schwarz across t, followed by the ordinary one-dimensional large sieve on each progression, gives

    sum_{theta in supp F^-} |S_U(theta)|^2
      <= |T|(L-1+D^2) sum_t |U_t| <= 2 N |U|.

Fourier inversion and Cauchy-Schwarz now prove

    number of sifted actual mixed edges
      >= (1-epsilon)V|A||B|
         -2N V(epsilon+1/(p0-1)) sqrt(|A||B|).

Choose epsilon<=c/32 and p0-1>=32/c. Then the relative error is at most 1/8 and the count is >=V|A||B|/2>=c^2 V N^2/2.

For each omitted split p<=p0, use the SAME orientation pi_p chosen to be coprime to w, and remove actual sifted edges for which pi_p^J divides their difference, with fixed large J. Only one valuation per small prime needs to be bounded; the other may be arbitrarily large. For r=p^J and each d|M,d<=D, simultaneous pi_p^J and chosen-component divisibility at primes of d is, on fixing t,s and the second progression coordinate y, one residue class of the first coordinate x modulo rd. This follows because w is a unit in Z[i]/pi_p^J and the CRT quotient is Z/(rd)Z. Therefore among ALL ambient ordered pairs the exact count is

    N^2/(rd)+O(N^2/L)

uniformly in d,r,offsets and step. Apply the pointwise upper sieve F^+ to these actual pairs. The number of sifted ambient ordered pairs in this high-power class is at most

    (1+epsilon)V N^2/r + O(D N^2/L).

The zero differences may be counted by the upper bound; actual mixed pairs are nonzero. Summing over finitely many small split primes and choosing J with sum p^-J<=c^2/32 shows that the bad sifted edges number <=c^2 V N^2/8 for all sufficiently large L. The error is negligible because D/L=O(L^-1/2) and V asymp_{p0,s}1/sqrt(log L) by Mertens AP. At least c^2 V N^2/4 actual mixed edges remain.

For any specified physical difference vector v, at most min(|A|,|B|)<=N mixed pairs realize it: given the first physical point the second is uniquely determined. This argument needs NO bound on the number of distinct difference-word preimages. Thus at least c^2 V N/4 distinct physical vectors remain.

For a given positive norm label ell<=L^C, Gaussian unique factorization gives: at each split p<=p0 at most J allocations of the exponent between conjugate components, since the chosen component exponent is less than J; at p0<p<=Y just one allocation since the chosen component is forbidden; for p>Y at most 2^sum v_p(ell) allocations, bounded by 2^ceil(3sC) since log Y>=log L/(3s). The ramified and inert exponents are forced and there are four units. Hence at most 4 J^#{p<=p0 split} 2^ceil(3sC) remaining vectors per norm. Dividing yields the claimed actual palette lower bound.

## Application and scope

For the preceding two conjugate Gaussian-weight slots, take w=alpha, L=q, and T indexing the remaining three coordinates. The step is primitive at split primes by gcd(alpha,conj(alpha))=1, and the height is polynomial in q. This gives the arbitrary-density theorem directly, without 9-fold kernel multiplicity. Even more, any sparse selection of whole long progressions from this ambient lift is itself an eligible W; the conclusion applies at fixed density within that much smaller ambient family. The step need not have unit norm and its prime factors may grow arbitrarily and occupy separated blocks. Fixed-small-coordinate offsets and long base directions are allowed. In particular, the full variable rectangular seed constructions with a long primitive coefficient at polynomial height cannot yield a little-o sequence at fixed positive density in their own progression ambient sets, regardless of their density in the former equal-sided ambient box.

A genuine remaining opportunity is a family having no long primitive-at-split-primes progression direction at height polynomial in its length, or masks whose density vanishes inside every such progression union. Another is to exploit steps whose integer content contains unbounded split primes, for which one cannot choose an invertible component at those primes. No conclusion for such families is asserted. The theorem does not give the desired upper bound and is not a root proof.

Internal review: unlike the first dense proof, the upper sieve works on the full ordered-pair space, not the difference box, so no dimension or difference-representation factor is incurred. Counting only one high exponent per small split prime suffices; this avoids an unnecessary assumption that the step is coprime to both orientations. Large sieve uses the same normalized quotient on all actual points; no averaging over random translations. The CRT sieve period may be huge, but the support of the lower approximant is rigorously restricted to low-denominator frequencies. Disjointness is used to exclude zero norms, and fixed c permits all sieve parameters to be fixed before L tends to infinity. This remains an ordinary mathematical proof reviewed by the same worker. Analytic inputs are the beta-sieve fundamental lemma, Mertens AP and Montgomery-Vaughan large sieve as in the preceding notes.
