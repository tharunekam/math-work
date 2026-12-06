# Universal bounded-density profiles on actual B₃ subsequences

There is one ordinary B₃ row A of nonnegative integers extending any given finite ordinary B₃ prefix, with signed coverage A+A−A=ℤ, such that for **every** Lebesgue measurable density 0≤f≤100^(−1/3) on [0,1], there are integers H→∞ for which
$$
H^{-1/3}\sum_{a\in A,\ a\le H}\delta_{a/H}\ \Longrightarrow\ f(t)\,dt.
$$
Thus the full closed family of such densities, including the uniform nonzero density, occurs on subsequences of the same integer row. They are compatible with limsup a(H)/H^(1/3)=1/3 and liminf zero. These are subsequences at selected scales, outside the stronger stationary hypotheses imposed by a positive lower cubic bound.

There is also an arithmetic version: a fresh critical block can approximate full-lattice averages against any prescribed finite collection of interval-and-phase tests, including phases varying with the chosen scale. A single row realizes every bounded profile ≤200^(−1/3) relative to Lebesgue times Haar on [0,1]×the profinite integers as a tagged subsequential limit. An adversarial phase selected after seeing the multiplier is not part of the finite-list assertion.

## Scrambling fresh residues while preserving an arbitrary old row

Use the Wang–Yang block of RecurrentSharpDiagonalWindows.md. For prime q>3 its q fresh bare integer residues R_j=18q³+q+9q²j+3q[j²]_q+[j³]_q in [0,28q³) are independent of the particular old row F. For each positive integer u with 3u max F<q, the union of uF and these fresh R_j is B₃ as integers (Wang and Yang, Proposition 2.3 and Lemma 3.1, https://arxiv.org/abs/2611.01871 ). It is therefore B₃ modulo every v≥100q³ since all its triple sums are below v. For gcd(u,v)=1 multiply the whole modular row by u⁻¹. In the new canonical representatives the old sites are their original integers, without movement. We may remove arbitrary fresh sites and retain exact B₃. Discarding any fresh site at or below a previously frozen finite cutoff costs at most that cutoff plus one.

Put F_q(h)=q⁻¹Σ_j exp(2πi hR_j/v). Orthogonality of cyclic characters and triple-sum uniqueness give
$$
\sum_{h\bmod v}|F_q(h)|^6\le 6v/q^3.
$$
There are at most six ordered matching triples for any ordered initial triple. This sixth-moment count is the only exponential-sum estimate required.

For v=100q³ and any fixed K and ε>0, take more than 600K ε^(−6) positive candidates u≡1 mod 10, bounded above by some integer U determined by K,ε. Choose q large compared with U, the old row and K. All candidates are units since q>U. For each 1≤h≤K the classes hu⁻¹ mod v are distinct across candidates: equality gives v|h(u−u′), impossible because K U<v. At most 600ε^(−6) candidates can be bad for this h by the sixth-moment count. Thus one u makes all first K nonconstant Fourier coefficients of the scrambled fresh row have modulus ≤ε. Allow K→∞ and ε→0. Trigonometric polynomial approximation gives weak convergence of the fresh probability measures to uniform measure on the unit circle. Interval discrepancies then tend uniformly to zero by a fixed fine partition and the absence of atoms in the limit, also at the cut between 0 and 1. Equivalently, for every prescribed finite partition and precision the desired approximation is available for every sufficiently large q.

## Thinning and diagonalization

On any finite rational interval partition choose a target step density taking values in [0,100^(−1/3)]. The scrambled q points have counts q times interval length up to an error o(q) in every bin. Since v=100q³, there are enough to keep a number differing from v^(1/3) times each target bin mass by o(q), even when the target attains its upper endpoint. Deleting all fresh sites below a fixed prior cutoff has negligible cost as q→∞. Prior sites themselves contribute o(v^(1/3)). Make partitions finer and errors smaller along an enumeration recurrent in a countable dense set of such step densities. Equivalently schedule finite 1/j-nets of all admissible measures for a metric for weak convergence; such nets exist by compactness, since the conditions 0≤μ≤100^(−1/3)dt are weakly closed on a compact interval. Every admissible measurable profile then occurs along a subsequence.

The intermediate counting ratios can also be controlled. At a stage with uniform interval discrepancy δ→0 for the unthinned fresh points, remove the entire initial [0,√δ v] portion (and the frozen cutoff); its normalized mass is O(√δ). Enlarge δ when necessary so the old site count m obeys m/q≤δ and all prior cutoffs are below √δ v. For x=t v≥√δ v, the normalized count is at most 100^(−1/3)(t+2δ)/t^(1/3)≤100^(−1/3)(1+2δ^(5/6)); for smaller x no new vertex has appeared. Hence these stages cannot raise a global upper limit of 1/3. After each stage fill unrepresented targets in [−v,v] with remote diagonal witnesses; choosing the remote bases sufficiently large bounds their own normalized ratio by 1/j, with no changes in the completed window. Interleave unmodified Wang–Yang blocks with q arbitrarily larger than the old maximum. Their internal ratios are uniformly ≤1/3+o(1), their endpoint ratio tends to 1/3, and their long preblock intervals force lower limit zero, as proved in RecurrentSharpDiagonalWindows.md. All stages preserve earlier rows and prescribed windows.

## Uniform finite tests and profinite tags

For a stronger finite control take a prime v∈[100q³,200q³] by Bertrand's postulate. Pick U positive candidate multipliers 1≤u≤U<q/(3(max F+1)), hence all units. For a function G on ℤ/vℤ write its normalized Fourier coefficients as c_h=v⁻¹Σ_xG(x)exp(−2πi hx/v). By Hölder and the sixth-moment bound, for every nonzero h,
$$
\frac1U\sum_{u=1}^U|F_q(hu^{-1})|\le (1200/U)^{1/6}.
$$
Here v prime makes the classes hu⁻¹ distinct for all h≠0. Fourier inversion and the triangle inequality consequently give
$$
\frac1U\sum_{u=1}^U\left|q^{-1}\sum_jG(u^{-1}R_j)-v^{-1}\sum_xG(x)\right|
\le (1200/U)^{1/6}\sum_{h\ne0}|c_h|.
$$
Sum this over any prescribed list of tests to obtain a single good multiplier. The tests may depend on q,v and the known base residues, before u is chosen.

Indicators of contiguous pieces of an arithmetic progression with any step invertible modulo v, multiplied by exp(2πiθx) in the ordinary representatives along the progression, have Σ|c_h|=O(1+log v) uniformly in θ and in the progression length. Indeed along the unwrapped progression x=a+d j the geometric series is bounded by min(length,2/|1−exp(2πi d(θ−h/v))|); as h varies the phases form a shifted evenly spaced v-grid because gcd(d,v)=1. Summing the reciprocal distances from the nearest integer and dividing by v gives the claim. In particular one may simultaneously prescribe finitely many moving phases in interval tests, or the intersections of physical intervals with fixed congruence classes. For fixed old F and list length take U=⌊q/(6(max F+1))⌋; the error O_F((log v)/U^(1/6)) tends to zero. For phases whose product is itself a character apply the same bound to that character. The comparison target is the average over all lattice sites [0,v), retaining any unavoidable phase resonance.

On rectangles I×{x≡r mod m} with m fixed, the full-lattice probability tends to |I|/m. The scrambled points consequently approximate Lebesgue times uniform residue measure on every fixed finite rectangle partition. Their physical mass q/v^(1/3) is at least 200^(−1/3), so the same thinning and diagonalization yield every measure dominated by 200^(−1/3) times Lebesgue×Haar on the profinite integers. Use nested moduli j! and shrinking meshes. Ordinary and tagged target schedules can be interleaved in the same row. Include the untagged interval tests whenever global upper-limit control is desired.
