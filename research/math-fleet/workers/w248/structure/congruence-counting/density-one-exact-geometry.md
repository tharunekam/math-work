# Sparse high-norm words and exact geometry at almost every original level

Let n range through all integers. Outside O(N^0.999) exceptional n in each dyadic interval [N,2N], the following simultaneous conclusions hold for all sufficiently large N. Constants and the lower threshold may depend on any prescribed vanishing digit-density bound below.

* Every nonidentity element of the projective principal kernel has registered word length greater than 6.724 log n. Consequently both signed and projective reduction preserve the entire integral ball and all exact sphere sizes through radius ⌊3.362 log n⌋ (and all integral identifications internal to this ball).
* The two signed lifts of the antipodal translation t^⌊n/2⌋, and its projective class, have distance greater than 6.724 log n. In particular the original signed diameter has this lower bound. The uniform previously proved liminf lower bound 6.695887… still holds on *all* large levels. This new stronger bound permits a power-saving exceptional set.
* Every integral word w of length at most R=⌊6.724 log n⌋ having o(R) rotation letters, with any fixed rate of approach to zero, is protected against all competing words of length ≤R: if v≡w projectively mod n then v=w in the integral projective group. The same exact-endpoint assertion holds for signed equality and the signed integral group. Thus, for example, the delay-two pure exponents extend through R−1 for almost all moduli, including odd ones. This concerns all the low-rotation words simultaneously, while competitors may use any number of rotations.

With 6.72 in place of 6.724 (and 3.36 for the ball), the exceptional count improves to O(N^0.91). These conclusions are valid with relative density one among primes as well. They concern the actual principal groups and registered generators, and distinguish an exact-ball conclusion from the much longer sparse-target conclusion.

## A certified upper bound on the number of near-maximal norm words

Use the integral PSL₂(ℤ) canonical normal form of signed-sharp-ratio.md and geometry/lyapunov-prefix.md. A projective word, up to bounded endpoint rotations and the choice of its first translation sign, is an alternating string of translation runs k_i≥1. Its marked length differs by a bounded amount from L=Σ(k_i+1); its operator norm is that of a product of C_k=[[k,1],[1,0]], up to orthogonal factors. This describes distinct integral endpoints. In particular repeated noncanonical spellings never multiply the count.

Put t=76, B=7,620,000,000. For a product P of four digit matrices its squared operator norm is ≤‖P‖_F², the sum of squares of its entries. The certificate proves

    Σ_(k1,…,k4≥1) ‖C_k1 C_k2 C_k3 C_k4‖₂^76 B^(−Σ(k_i+1)) < 0.994581 < 1.

On digits 1,…,10 the 10,000 terms are evaluated by raising the integer squared Frobenius norm to 38, with all weighted terms rounded upwards on the 10²⁴ grid. They sum to at most 0.993790008. For the infinite remainder use ‖C_k‖≤k+1. The scalar series (k+1)^76/B^(k+1) beyond k=10 is bounded by twice its first term, since consecutive ratios are at most (13/12)^76/B<1/2. The union bound for any of four digits exceeding 10 costs ≤4 times this scalar tail times the cube of the entire scalar upper series. All terms, ratios and rounded sums are checked with integers.

Split an arbitrary finite digit string into consecutive blocks of four and a remainder of fewer than four. The sum of ‖P‖^76 B^(-L) over every such string is finite by submultiplicativity and a geometric series. The bounded normal-form endpoint discrepancies give, uniformly in r and H≥1,

    #{integral endpoints W : |W|≤r, ‖W‖≥H} ≤ C B^r H^(−76).

The certificate verifies log B<22.7541 using a lower Taylor sum for exp(22.7541). For r≤c log(2N)+O(1) and H≥N^(2−o(1)), the candidate count is at most N^(22.7541c−152+o(1)). At c=6.724 its exponent before o(1) is 0.9985684; at c=6.72 it is 0.907552.

## Systoles and antipodes

For a nonidentity hyperbolic W in the projective principal kernel, choose a signed representative congruent to I; determinant one gives n² dividing tr W−2 and tr W−2≠0. With a fixed sign convention for listing endpoints, allow either tr W−2 or tr W+2. In particular ‖W‖≥(n²−2)/2. There are no elliptic elements in this kernel at large n, and a nonidentity parabolic has marked length ≥n. Both facts are proved in strict-growing-prefix.md from the determinant identity and the conjugacy of integral parabolics to t^j. For each of the candidate W just counted there are N^o(1) possible moduli: every eligible n divides one of at most two nonzero trace integers of polynomial size in N, and the elementary divisor bound applies. Summing over W proves the systole count.

If two signed integral ball elements of radius r have the same reduction, their difference word gives a projective kernel element of length at most 2r. If that element is the integral projective identity, the two actual matrices differ by a possible central minus sign only, which is distinct modulo n>2. This proves the exact-ball assertion.

For the antipodal point use the proven rational-target dichotomy of ../antipodal-translation-bound.md. For even n set M=I, for odd n take M=T^(−1/2), independent of the modulus within either parity. Choosing the matrix sign so that W lifts the desired projective translation gives K=W M⁻¹=I+(n/2)X with X integral. In the nonzero determinant case, 4(tr K−2) is a nonzero integer divisible by n² and |tr K|≤(5/2)‖W‖. In the remaining parabolic case |W|≥(n−1)/2, already too large. The same high-norm enumeration thus applies, with H≥(n²−8)/10, and at most four possible fixed trace integers per integral endpoint when both signs and parities are considered. There is no dependence of M on the varying target exponent beyond the parity choice. The claimed distance follows for both signed lifts by projection.

## Uniform protection of low-rotation targets

Fix any J(R)=o(R), and take integral words of length ≤R with at most J(R) occurrences of S or S⁻¹. Collapse adjacent translations within each run; alternatively start with their integral canonical spellings when those already have the stated property. There are at most exp(o(R)) *endpoints* of such words. Indeed the ordered nonnegative run lengths with total at most R and at most J+1 runs have at most a binomial stars-and-bars count exp(o(R)), and the translation signs and rotation signs contribute at most 2^O(J+1). This bound includes empty translation runs. Also ‖w‖≤∏(k_i+1)≤(1+R/(J+1))^(J+1)=exp(o(R)), since rotations are orthogonal. These statements stay uniform for R in the dyadic interval, replacing J by its supremum there.

If a competing word v of length ≤R has the same projective residue but a different integral projective endpoint, K=v w⁻¹ is nonidentity in the principal kernel and has length at most 2R<n. It must be hyperbolic. Consequently ‖v‖≥(n²−2)/(2‖w‖)=N^(2−o(1)). For each fixed pair v,w of integral endpoints, the nonzero integer tr(v w⁻¹)−2 or tr(v w⁻¹)+2 has polynomial size in N and is divisible by n². Hence it specifies N^o(1) possible moduli. Multiplying the pressure count of v by the subpolynomial number of w and allowed moduli gives the same two exceptional exponents. No probabilistic assumption about divisibility or about the modulus is used.

The signed conclusion follows since integral projective equality leaves only two distinct signed matrices, which cannot agree mod n>2 unless equal. In particular to compare a signed spelling of length ≤k+1 with either sign of T^k for k≤R−1, first use the projective assertion with w=T^k. In the integral projective group only the pure word realizes the length k, and parity excludes length k+1; two signed rotations provide the matching delay-two upper bound. Thus the original signed central delay is two throughout these exponents at the nonexceptional levels.