# Bilaterally erased clouds: radial residue partition, actual shells, and their obstruction

Research only; the exact balanced root is still open.

## 1. Exact two-sided radial partition

Let g be a nonzero Gaussian integer of norm S, and P,L be positive coprime integers. Consider finite clouds A contained in P g Z[i] and B contained in L g Z[i], with zero excluded from both. Write a=P g u, b=L g v. The actual squared label k=N(a-b) satisfies

    k/S = P² N(u) + L² N(v) - 2 P L (u dot v).
    k/S mod P = L² N(v) mod P,
    k/S mod L = P² N(u) mod L.

Consequently k determines the pair of quotient-radius residues (N(u) mod L, N(v) mod P); cancellation is valid because P,L are coprime. The attained palettes of different pairs of residue classes are disjoint. This partition is only within the specified pair of clouds; different original orientation-type pairs need not be separated.

For nonempty residue class A_s, let a_s be its cardinality, alpha_s the number of distinct quotient norms N(u) attained in it. Define b_r and beta_r similarly for B_r. Fix any pin u in A_s. In B_r a fixed squared-distance label and fixed quotient norm force a fixed dot product with u, since P,L nonzero. A line normal to a nonzero u intersects a fixed Euclidean circle in at most two points. For an elementary proof, write the perpendicular determinant det(u,v). The identity

    dot(u,v)² + det(u,v)² = N(u) N(v)

fixes the square of the determinant, hence leaves at most two possible determinant values. The ordered dot and determinant determine v uniquely since N(u)>0. Thus a fiber of one distance at this pin has at most 2 beta_r points. Reverse the roles to obtain 2 alpha_s. The complete attained palette K of this cloud pair therefore satisfies

    K >= sum_(s,r) max( ceil(a_s/(2 alpha_s)), ceil(b_r/(2 beta_r)) ).

Every summand is positive. In particular K is at least the product of the numbers of nonempty radius-residue classes. This uses actual attained norms, not the count of admissible radii or an upper-envelope count.

If the common physical radius is R, quotient norms for the target lie in [0,R²/(S L²)]. Within a single residue modulo P there are at most 1+floor(R²/(S L² P)) integer norms. Consequently

    K >= |B| / (2(1+floor(R²/(S L² P))))
    K >= |A| / (2(1+floor(R²/(S P² L)))).

For the subperiod condition 4R²<Q=S P L U (U the product of the unused slots), these become the weaker but useful real bounds

    K >= |B|/(2(1+U/(4L))),
    K >= |A|/(2(1+U/(4P))).

Thus if |A|,|B| are each >= c n with c>0, a sequence attaining o(n/sqrt(log n)) would necessarily have U/max(P,L) / sqrt(log n) tending to infinity. Even a large unused-product ratio is not sufficient: actual norm residues and occupied levels must permit large fibers. The case P=1 or L=1 also satisfies the partition and bound with the unique residue modulo 1.

## 2. Equal-quota fully erased row-column masks

The first experiment retains the previous two independent 2x2 row-column blocks, all four types in each color, disjoint parity, quarter-turn orbit closure. For each of the 24 permutations pairing types, erase all exclusive factors of both sides of a paired type pair, use the smaller feasible erased quota, and fill with strict orbits. Select the schedule maximizing the number of paired erased orbit-pairs under the control radius, 16 times its squared radius, or the subperiod cap; ties use minimum radius. Pools are bounded quotient squares [-18,18]^2. Three separated block pairs (including a new medium-skew pair) and four sizes 32,64,128,256 produce 36 initial/final pairs. All complete mixed distance spectra have gcd one; each mixed pair has a shared selected prime in each block (not necessarily a shared rational prime-square).

On the highly skewed block, equal-control-radius masks have complete K=244,972,3846,15271 versus controls 256,1024,4093,16242. The last has 12288 bilaterally erased mixed edges and three full 64-point clouds per color. Across all first-experiment cases, max pinned fiber in any bilateral cloud pair is 2, despite the broad fully erased classes. At n=256 the unskewed subperiod-cap K=14755 versus 16060, but its physical radius is larger. The variable fullDouble in the raw experiment is a total cloud-edge-minus-palette count, NOT a double-orbit-overlap count. The reported lower bounds are valid separately for each type-pair; sums across type-pairs are only diagnostics, not global lower bounds.

## 3. Explicit reciprocal shell construction outside the matching regime

Take P=13*109, L=17*113, g=(1+2i)(1+10i), S=505, M=2SPL. Choose w_base=L-2P and factors alpha_j=1+M*4^j+iM, 0<=j<k. Let W consist of products w_base times one choice of alpha_j or conjugate alpha_j per j. All W points have common nonzero norm and are congruent modulo M. The saved finite cases test exact distinctness. In fact angles theta_j=atan(M/(1+M4^j)) strictly decrease sufficiently fast for uniqueness: theta_(j+1) < theta_j/2, since tan(theta_j/2)=t/(sqrt(1+t²)+1), t<=1, and t_(j+1)/t_j=(1+M4^j)/(1+4M4^j)<1/3 for M>2. More strongly this ratio <= (1+M)/(1+4M)<1/3, so theta_(j+1)<theta_j/2 by monotonicity; theta_j>sum_{l>j}theta_l. Also sum_j theta_j<2theta_0<pi/2. Distinct sign sequences then have distinct total arguments modulo 2pi. This is an elementary construction of distinct W; the finite replay does not rely on floating-point angles.

Select w*=W[0], a0=2P (real Gaussian integer). Use physical clouds

    A_i = g(a0+w* - w_i),
    B_j = g(a0+w_j).

All A_i are divisible by P g, and B_j by L g, since w_i≡L-2P mod M. Modulo M the respective pre-g points are 2P and L, so the complementary factor statuses at the six small primes and disjoint parity are exact: the A cloud erases its two exclusive primes, the B cloud erases its two exclusive primes, both have the common selected g and no other small factors. The remaining slot primes are chosen larger than every shell point's norm, so neither divides any shell point. The special points A_0=g a0 and B_0=g(a0+w*) are distinct. For all i,j,

    N(A_i-B_j) = S N(w_i+w_j-w*).

At i=0 or j=0 the label is the SAME S N(w*), so each of the two opposing special pins has an attained fiber containing the entire opposing shell. This is not merely a necessary congruence or envelope. The cross-label expression is symmetric in i,j; hence a shell of m=|W| points per color has at most m(m+1)/2-m+1 labels. Equality is observed in the five finite cases, not claimed for all k.

For the five finite experiments choose two unused split Proth primes > shell radius², with explicit certificates p=h*2^e+1, h odd positive and h<2^e, witness a^((p-1)/2)=-1 mod p. For completeness: for every prime divisor q of p the multiplicative order of a mod q divides h*2^e but does not divide h*2^(e-1); hence 2^e divides q-1 and q>=2^e+1>sqrt(p). A composite p would have a prime divisor <=sqrt(p). This proves primality; each saved Gaussian generator is also checked by its exact norm. The radius cut 4R²<Q is independently checked after filling other types, not inferred from existence of unused primes. For an unbounded isolated shell-pair construction one can use arbitrarily large ordinary split primes (infinitude of primes 1 mod 4), not an unproved infinitude of Proth primes. Since P,L,S fixed and the two unused primes grow rapidly, this is NOT a growing weighted prime-mass mechanism. Moreover in the four-type completion the type selecting both huge primes has its subperiod quotient capacity bounded by the product of the six fixed small primes; unbounded equal-quota completion with these fixed six primes is not justified. The complete balanced masks and Proth certificates are finite experiments only.

Five balanced masks n=16,32,64,128,256, shell size n/4, fill the other three types with strict points of the same quota. No quarter-turn closure is imposed on this experiment; strict controls are likewise not orbit-closed. All points satisfy exact type/parity, disjointness, primitive spectra and subperiod caps. The n=256 shell realizes 64 distinct targets at each special pin (one label for that cloud), with label multiplicity exactly 127 in the COMPLETE palette. The shell-pair K is 2017 and the complete K=36259 versus strict control 17231. Complete special pin palettes have 193 labels each, not one, because mixed pairs are included. All five shell constructions are at most their controls' physical radii but are worse in full palettes. Thus growing reciprocal shell coincidences in the tested masks do not improve the root; the unbounded isolated pair construction is not an unbounded balanced four-type certificate.

## 4. Rigorous geometric obstruction to large reciprocal shells

Pach and de Zeeuw, Distinct Distances on Algebraic Curves in the Plane, Combinatorics, Probability and Computing 26 (2017), 99–117, Theorem 1.2, DOI 10.1017/S0963548316000225, https://arxiv.org/abs/1308.0177 and https://www.cambridge.org/core/journals/combinatorics-probability-and-computing/article/abs/distinct-distances-on-algebraic-curves-in-the-plane/0C7AC997A40A263E521284A61804CE46, gives a uniform lower bound c_d min(m^(2/3)n^(2/3),m²,n²) for distinct distances on two irreducible curves of bounded degree d, excluding parallel or orthogonal lines and concentric circles.

Here the two reciprocal shells are on circles centered at the two distinct opposing pins. Radii positive by disjointness, circles irreducible of degree 2, centers distinct, so none of the exceptional cases applies. Thus their cross-palette is Omega(m^(4/3)) for equal shell sizes, uniformly in the growing coordinates. Taking a fixed positive proportion of each color on one such pair of circles can NEVER yield the desired asymptotic. More generally if the two colors have maximal pinned-fiber sizes M_A and M_B, choose a maximizing pin from each color and equal-size subsets of their respective opposing shells of size min(M_A,M_B). The same theorem yields K >= c min(M_A,M_B)^(4/3). Consequently any balanced root construction must have min(M_A,M_B)=o(n^(3/4)/(log n)^(3/8)); this does not forbid distributed logarithmic-size fibers. This external theorem is used mathematically only, not claimed imported into Lean.

## 5. Independent review and next direction

Separate BigInt replay from committed bytes uses expanded norm/dot expressions, split-coordinate roots, exact attained radial cells, quotient norm histogram and actual fiber counts; it does not use the generator search routine. It checked 82 configurations, 1,741,312 complete mixed edges, 124,528 actual bilateral-erasure edges and radial-cell tests, 210,994 pinned fiber checks, 211,170 norm-level checks, ten exact Proth certificates, and 5,456 shell identity checks. Twelve equal-or-smaller-radius improvements occur in the first experiment, counting repeated caps. All special shell labels and exact complete palettes agree with the source. This is separate same-worker computational review; not external human review or new Lean verification.

The accompanying Lean algebra isolates the exact modular decompositions, determinant rigidity and reciprocal shell identity; it is staged uncompiled. No new official checker result. The 501-declaration research checker remains queued; aggregate unchanged. The next direction is distributed moderate-size fibers shared among many pins, not macroscopic reciprocal shells. The radial partition makes concentrated norm residues necessary but not sufficient in fully erased pairs. Seek simultaneous control of the radial class counts and mixed pairs, with growing split-prime weight; do not turn the two-circle obstruction into a claim about general planar masks. The fixed-proportion epsilon/H criterion remains unchanged.
