# Private AP denominators: exact polynomial decoder and primitive-word obstruction

RESEARCH ONLY — exact root Erdos661.erdos_661 remains open. Scope: positive balanced construction with rational scalar private blocks in a common arithmetic progression, and its actual palette limits. Generation 167 has a live separate foreground claim (expires 2026-12-13T20:42:00Z as observed after first checkpoint). This continuation does not claim root ownership or edit its aggregate checker, STATE, CLAIM, or registries.

## Construction, exact decoder

Let b>=2, q_i>=2 (i=0,...,b-1) with at least one even q_i. Set U=product q_i^2 and S_i={0,...,q_i-1}^2 in Z[i]. Choose pairwise coprime positive odd integers Q_i=A+iD, D>0. Put P=product Q_i and w_i=P/Q_i. Let M=lcm(1,...,b-1), and assume
    Q_i>max(2(q_i-1)^2, 2 B_i, 2(q_i-1)),
    B_i=sum_{j != i} 2(q_i-1)(q_j-1) M/|j-i|.
Embed words by Phi(a)=sum_i w_i a_i. Reduction of each coordinate mod Q_i recovers the local digit, since w_i is invertible and the coordinate range is shorter than Q_i. The same argument gives injective difference-word embedding. Color by parity of the sum of all integer coordinates; each color has U/2 points (an even local side has equally many parities). Odd-parity difference words, with each coordinate in [1-q_i,q_i-1], are precisely all mixed differences up to orientation: independently choose the two endpoints in the local boxes; odd parity makes their colors opposite, and reversing the word does not change squared norm. No artificial mixed-pair deletion.

For a difference word d, define t_i=N(d_i), g_ij=Re(d_i conjugate(d_j)), and
    h_i=sum_{j!=i} M g_ij/(j-i).
These are integers with |h_i|<=B_i. From the identity
    1/(Q_i Q_j)=(1/Q_i-1/Q_j)/(D(j-i))
one obtains
    L=N(Phi(d))=P^2 sum_i t_i/Q_i^2 + 2P^2/(DM) sum_i h_i/Q_i.
Equality of actual L first gives t_i=t'_i via reduction modulo Q_i and the local bound. The remaining equality is sum (h_i-h'_i)/Q_i=0. Multiply by P and reduce mod each Q_i; since |h_i-h'_i|<=2B_i<Q_i, this implies h_i=h'_i. Conversely these identities imply the same L. This proves an EXACT attained scalar palette decoder (t,h), not a necessary-condition count. No primality assumption on Q_i is needed. The same decoder works on arbitrary submasks (only actually attained words used).

There are genuine extra collisions: distinct Gram vectors can give the same (t,h). In six tested digit sizes we exhibit a common pin fitting two such differences with different Gram vectors, both of odd parity. Example q=(2,2,3,3), Q=(2293,2341,2389,2437): pin (40060719543,26163207962), targets (26163207962,0) and (13349829949,13349829949). Their common squared distance is 877654279006889313005. The word witness and every attained palette are in ap-palettes.json.

## Active separated split-prime mass and subperiod radius

For every b choose b finite disjoint sets of prescribed split primes, in arbitrarily separated ranges above b and all local norm bounds. By divergence of the sum log(p)/p over split primes (the same arithmetic input as previous private-block constructions), the total weight may grow without bound. Take D a positive multiple of 4 and of all primes <=b, with no other prime divisors. By the elementary CRT choose A≡1 mod D and A≡-iD mod each prescribed prime in block i. Increase A by multiples of the combined CRT modulus to meet all bounds and make sum_i(q_i-1)/Q_i as small as desired. The Q_i are pairwise coprime: a common prime divisor would divide (j-i)D, hence divide D, but A≡1 mod D. Each prescribed prime divides its own block and no other. Extra prime factors of the Q_i need NOT all be split; the prescribed active split-prime blocks, not a claim about all prime factors, carry the unbounded weight.

For each prescribed p in block i the reduction of L is zero exactly when d_i=0, since p exceeds the local norm bound. Mixed edges with a single unit digit step give both divisibility and nondivisibility witnesses for each p. In particular the full spectrum has gcd one because the labels w_i^2 occur and gcd_i w_i=1. There is no inactive padding to obtain the prescribed weight. About the geometric center the radius satisfies R/P <= (sqrt(2)/2) sum_i(q_i-1)/Q_i, tending to zero under the above choice. The finite experiments use only split primes as the Q_i. The asymptotic CRT construction can have extra prime factors and arbitrary (including superpolynomial) height.

## Polynomial spectral-factor classification

Put z=A/D, and let
    F_d(X)=sum_i d_i product_{j!=i}(X+j) in Z[i][X].
It has degree at most b-1, and its value at -i is d_i times the nonzero integer product_{j!=i}(j-i). A nonzero word gives a nonzero polynomial. The AP decoder implies that words at equal actual distance satisfy the polynomial identity
    F_d(X) conjugate(F_d)(X) = F_e(X) conjugate(F_e)(X).
Indeed, for all real X away from the poles, the squared modulus of sum_i d_i/(X+i) has partial fraction expansion sum_i t_i/(X+i)^2 + (2/M) sum_i h_i/(X+i). Multiply by the square of the common denominator. Conversely this polynomial identity implies equal actual squared distances, since z is not a pole. Thus the spectral factorization is exact for attained labels, not a numerical approximation.

Call a nonzero difference word primitive if its Gaussian coordinate gcd is a unit. Fix one polynomial label and restrict to primitive words. Write d=degree(F), <=b-1. At a real root the multiplicity in a factor is forced by the product F conjugate(F). At a nonreal conjugate pair with product multiplicity m at each root, there are at most m+1<=2^m allocations of the two multiplicities to the factor. Across all roots, sum of such m is <=d, so at most 2^d allocations. For a fixed allocation, the factors differ by a scalar lambda of modulus 1. Evaluating at -i for any nonzero digit gives lambda=e_i/d_i in Q(i). If the original word is primitive, Gaussian Bezout for its finitely many digits gives lambda in Z[i], since every lambda*d_i is an integer Gaussian digit. A Gaussian integer of norm 1 is a unit, leaving at most four choices. Consequently, each actual distance label has at most
    4 * 2^(b-1)
distinct attained primitive difference words, uniformly in all local side lengths and in the height. This bound is on WORDS, not mixed pairs; ordered edge multiplicities must be controlled separately.

## Uniform primitive-word estimate

The following bound works both for independent uniform ordered pairs in the full product box (d_i=a_i-b_i) and for independent uniform difference digits in the full difference alphabet. Reorder slots only for this probability argument by increasing q_i; let m=floor(b/2), h=b-m, b>=4. If the first m differences are all zero, probability <=4^(-m). Otherwise a common Gaussian prime has norm r<=2 q_m^2.

For any Gaussian prime pi of norm r>=2 and any square of side s>=2 in the integer grid, a coset has at most ceil(s/2) points per row: the additive order of 1 mod pi is at least 2. Its relative mass is at most 2/3. The same bound applies to the probability of divisibility of a difference of two independent uniform points (sum of squares of coset masses <= maximum mass). Also when r<=2 s^2, packing disks of radius sqrt(r)/2 around the coset points in a square of side at most s+sqrt(r) gives relative mass <=16/r; the crude constant 16 is larger than (4/pi)(1+sqrt(2))^2. These bounds apply to either model, with s=q_i or s=2q_i-1 respectively. Since q_i>=q_m for the remaining h slots, the 16/r bound is valid on all those slots for every candidate prime. 

There are at most 289 Gaussian integers of norm <=64. For the dyadic norm band (64*2^k,64*2^(k+1)] there are at most 1152*2^k Gaussian integers, using (2sqrt(R)+1)^2<=9R. By independence and the union bound (overcounting associates does no harm), the probability of a nonprimitive word, including zero, is bounded by
    eta_b = 4^(-m) + 289*(2/3)^b + 2304*4^(-h).
For the tail use sum_k 1152*2^k*(16/(64*2^k))^h <=2304*4^(-h) since h>=2. In particular eta_b tends to zero exponentially, uniformly over all q_i>=2, even if the q_i grow arbitrarily quickly. The conditioning on first-half nonzero is not used to assert any false conditional independence: simply bound the event by the union of unrestricted divisibility events for primes with the resulting deterministic norm cutoff, and bound the first-half zero event separately.

## Actual full-mask and arbitrary-density palette obstructions

In the full difference alphabet, T=product (2q_i-1)^2; exactly (T-1)/2 words have odd parity (the product of the coordinate alternating sums is 1). For b sufficiently large, eta_b<1/8 and at least T/4 words are both primitive and odd. They are all attained mixed words. With n=U/2, spectral factorization gives
    K/n >= (1/4) product_i ((2q_i-1)^2/(2q_i^2)) >= (1/4)(9/8)^b.
Thus the positive full AP mask construction is asymptotically obstructed for growing b, regardless of physical height, selected split mass or local seed growth. The genuine extra mergers observed in the experiments do not suffice. This result does not address fixed b with unbounded q_i.

For arbitrary disjoint submasks A,B of the embedded box with |A||B|>=2 eta_b U^2, at least |A||B|/2 mixed edges have primitive difference words. Use Cauchy-Schwarz on the attained primitive words; their representation counts are bounded by the full-product multiplicities. The full local additive energy is
    E(q) = (q^2 + 2 sum_{s=1}^{q-1} s^2)^2 = ((2q^3+q)/3)^2.
Consequently the primitive attained word count is >=(|A||B|)^2/(4 product E(q_i)), and
    K >= (|A||B|)^2/(2^(b+3) product E(q_i)).
For |A|,|B|>=c U and all q_i>=3 this yields
    K/U >= (c^4/8) product_i [9/(2(2+1/q_i^2)^2)]
         >= (c^4/8) (729/722)^b
as soon as eta_b<=c^2/2. In particular fixed-positive-density masks in the growing-dimensional AP family with all local sides >=3 cannot reach the balanced root scale, even with wildly varying sides. The product inequality applies to mixed side-2/side>=3 alphabets but may be weak there. It also gives a quantitative constraint for vanishing densities satisfying the explicit edge threshold; it does NOT uniformly rule out accuracy-dependent H or arbitrary sparse masks.

## Executed experiment and review

Six AP/control pairs: 781352 odd difference words per construction choice across sizes, 1562704 in the 12 actual palettes; 1396864 complete mixed edges (one orientation, across three smaller sizes and both choices), or 2793728 oriented evaluations for both colors' pinned histograms. Two implementations: JavaScript BigInt recursive enumeration and Python arbitrary-int itertools enumeration. Exact full decoder count agrees with every AP palette. All actual spectra primitive; all 12 satisfy R/P<0.003 (via the centered-box bound, AP and nearby-prime controls). Largest n=5832: actual AP K=47491 vs nearby-prime control 47878, generic Gram count 47899, full compact-grid upper bound 2020. The grid number is an actual lex-trimmed complete palette only where grid_exact=true; otherwise it is a valid upper bound from a full larger checkerboard (not asserted attained after trimming). For n=648, 232 pins of EACH color have maximal pinned multiplicity at least 4 in the AP mask, vs 200 in the nearby-prime control. All six witness pairs fit a common pin. The AP/control comparison is not equal radius and the control is not an optimized generic control.

Review: exact t-decoding is valid modulo composite Q_i because w_i is a unit and t_i is strictly smaller than Q_i. Cross equality is then linear in h, and the chosen height ensures strict bound. Polynomial allocation is counted only after proving identical rational-function norm, not by assuming a single evaluation determines coefficients without the decoder. Scalar normalization needs primitive word gcd, not merely gcd of the complete scalar spectrum. The primitive probability estimate and Cauchy-Schwarz use the entire box pair distribution before restricting to coupled masks. No external reviewer; same-worker separate-language exact arithmetic and a separate proof review. Initial Python AP search with step 48 for b=5 was corrected: a length-five prime AP with first term >5 requires step divisible by 5. Final step 4*lcm(1,...,b) avoids that obstruction. The experiments do not produce a root-scale construction. Elementary Lean interfaces are staged, not compiled or asserted kernel-accepted. No official root submission or proof of the root. Foreground aggregate checker and live ownership untouched.
