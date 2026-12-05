# Arithmetic corollaries for varying imaginary quadratic fields

Let E range over imaginary quadratic fields with fundamental discriminant Δ<0. Write n for the size and R for the usual positive rare-length count of a finite planar configuration similar to a subset of E.

## Large signed index of three

The sparse-rectification induction in ramified-sparse-rectification.md only requires b/p→0 for each child alphabet being treated; the global ratio n/p bounds this quantity but is optional. In particular suppose p≥5 ramifies in E and its signed multiplicative index [𝔽_p×:⟨−1,3⟩] tends to infinity along a sequence. If R≤r were bounded, every occupied-depth grade set T, on signed nonzero differences, would have at most r multiplication-by-three components. Each component has at most |⟨−1,3⟩|/2 vertices. For a largest parent's b child digits this gives b≤1+2|T|≤1+r|⟨−1,3⟩|=o(p). The random projection (unnecessary when k=𝔽_p), bounded-doubling diameter theorem and signed path packing therefore apply at each induction step, giving bounded n. Consequently R→∞ whenever n→∞ and the signed index tends to infinity, without any relation between p and n. The same conclusion applies in the general fixed-residue ramified setting of the companion note.

## A uniform statement for almost all discriminants, without GRH

For all sufficiently large X, all but at most

    X exp(−c log X/log log X)

integers D≤X, with an absolute c>0, have the following implication: if −D is a negative fundamental discriminant, every corresponding configuration satisfies n≤(log X)^{2R}. One can restrict to fundamental discriminants, or further to prime fundamental discriminants, with a relative exceptional density tending to zero. The assertion for a good field is simultaneous in all coordinate heights and site counts.

Take Y=(log X)/4 and let Q be the product of all primes q≤Y with q≡1 mod 3. These primes are at least seven. If any such q divides Δ one may use n≤q^R at the ramified prime. If any has quadratic character (Δ/q)=−1, it is inert in E and splits in ℚ(ζ₃); the triangle-free norm shell argument gives n≤q^{2R}. Thus a field not covered by either estimate has Δ in the nonzero square classes modulo every q|Q. Chinese remaindering leaves at most Q 2^{−k} allowable classes modulo Q, k the number of these q. The elementary Chebyshev upper bound, or the prime number theorem, gives Q≤X for this choice of Y. Hence the number of exceptional integers is at most (X/Q+1)Q 2^{−k}≤2X 2^{−k}. The prime number theorem in the fixed arithmetic progression 1 mod 3 gives k≫log X/log log X. Standard positive density of negative fundamental discriminants, or the fixed-progression prime number theorem for the prime family, justifies the relative-density formulations. For the good fields the resulting lower bound is R≥log n/(2 log log X), already unbounded if log n/log log X tends to infinity.

## GRH uniformity with few ramified primes

Under GRH, consider any sequence of imaginary quadratic E not equal to ℚ(ζ₃) with n→∞ and with ω(|Δ|)=n^{o(1)}, where ω counts distinct prime divisors. Then R→∞ with no bound on |Δ| or the coordinate heights. In particular this includes arbitrary prime fundamental discriminants other than −3. To prove it, if R≤r then a prime above 2 cannot ramify for n>2^r, by the dyadic theorem. For each ramified p≥5 the quantitative sparse-rectification bound would force p<C_r n once n>[12(r+1)]^r. Odd prime divisors of a fundamental discriminant have exponent one, and its factor at 2 is at most 8. Thus log|Δ|≤O_r((1+ω(|Δ|))log n)=n^{o(1)}. The GRH bound in discriminant-uniform-field-bound.md, n≤[C(1+log|Δ|)]^{4R}, is incompatible with this and n→∞.

These are conventional inferences. They do not establish uniform growth in the Eisenstein field, nor for all possible varying discriminants.
