# A ramified norm obstruction for the decimal minima of any pumping construction

For any decimal input with L digits define c to be its units digit, a its leading digit, and C the value of the L−1 digits min(xᵢ,xᵢ₊₁), units first. The exact identity in DigitNorm.lean gives, for centered input and output indices U,V of a triangular pair,

    11U²−10V² = 1+8c+8a·10ᴸ+160C.

## A weighted polynomial test

Suppose a nonzero rational polynomial F satisfies F=11U²−10V² with U,V rational polynomials. Fix coprime integers s,e with e positive and odd. Give the monomial fᵢXⁱ the weight ev₁₁(fᵢ)+si. Take the smallest weight among its nonzero terms. On that face retain each coefficient's 11-adic unit part modulo 11. The resulting nonzero polynomial in F₁₁[X] is always a nonzero scalar times a square.

To see multiplicativity of the face polynomial, take the product of the two nonzero polynomials of lowest-weight unit coefficients in F₁₁[X]. For each fixed output exponent all products from the two selected faces have the same 11-adic valuation. At that exponent, products from higher weights have strictly higher integral 11-adic valuation. Their reductions therefore vanish after division by the lowest power. The product of the two reduced polynomials is nonzero, so the minimum weight of the product is the sum of the minima and its reduced polynomial is the product of the reduced polynomials. In the norm formula the minimum weights of the two summands are e+2w(U) and 2w(V), of opposite parity. Only one summand reaches the minimum. If one input polynomial is zero the single remaining term gives the same conclusion.

In particular, a binomial A Xʲ+B with AB≠0 is impossible if the reduced denominator of (v₁₁(B)−v₁₁(A))/j is odd. Take that quotient for s/e, so the two terms share the minimum. A nonconstant binomial with nonzero constant and leading coefficients is never a scalar times a square over F₁₁. For a square, the least positive exponent i in its square root has nonzero coefficient 2g₀gᵢ in the product, whereas its degree is at least 2i. The finite-field support argument is also checked in ElevenSquareSupport.lean. In particular two coefficients of equal 11-adic valuation are impossible, including negative valuations of either parity.

## Any single repeated envelope with an 11-adic pole is excluded

Fix a nonempty low-to-high digit period r₀,…,rₜ₋₁. Consider actual input strings for which all adjacent minima, from the units upward, follow this period for the entire L−1 positions. Write Q=10ᵗ, Z=∑rⱼ10ʲ, z=Z/(Q−1), and fix s=(L−1) mod t. Write Pₛ=∑_{j<s}rⱼ10ʲ. Summing the complete copies and last partial copy gives

    C = κ·10ᴸ − z,       κ = (z+Pₛ)/10^(s+1).

If v₁₁(z)<0, then κ has the same valuation as z. The norm polynomial's two coefficients, A=8a+160κ and B=1+8c−160z, both have valuation v₁₁(z), irrespective of the two end digits. Multiplication by an integral or negative power of ten does not change this valuation.

Fix any nonconstant rational polynomial index family P(10ᵏ), or any unbounded synchronized finite word template as defined in ISOLATED.md. Infinitely many triangular pairs with this global minimum pattern would yield an infinite subsequence with fixed leading digit, units digit and s. On that subsequence L=b+jk, j>0, as shown there. The required input and output discriminants are genuine polynomial squares by the same power-of-ten square-values lemma. Their polynomial norm would be A10ᵇXʲ+B. The equal-valuation criterion rules this out. The argument also excludes every infinite context-free sublanguage of canonical triangular pairs following that fixed envelope, by the ordinary pumping lemma. For instance the periodic minimum digits (1,1,3,2) are realized by the dense input cycle (2,1,3,3), all written units first. Here Z=2311 and Q−1=9999, so z has a pole at 11. All four decimal phases have the same pole order because multiplying an eventually periodic value by ten and adding an integer preserves a negative 11-adic valuation.

## Proportion of realizable minimum patterns

We count words with a distinguished starting position, allowing a repeated smaller period. A cyclic word r of length t is realizable as the sequence of adjacent minima on some cyclic decimal input exactly when rᵢ≥min(rᵢ₋₁,rᵢ₊₁) at every position. Necessity follows because each adjacent input digit is at least both minima incident to it. Conversely xᵢ=max(rᵢ₋₁,rᵢ) gives min(xᵢ,xᵢ₊₁)=rᵢ whenever that condition holds.

For each fixed h≥1, let m=11ʰ and q=ordₘ(10)=2·11^(h−1). As t tends to infinity through multiples of q, the residues Z mod m are asymptotically equidistributed among the realizable cyclic patterns of length t, with relative error exponentially small in t for this fixed m. In particular at least 10/11−o(1) of realizable even-period envelopes are excluded by a pole. For t=2·11ʲ the excluded fraction tends to one.

Here are the details of equidistribution. Form the directed graph on pairs of digits (a,b) with edge to (b,c) whenever b≥min(a,c). Every vertex reaches (0,0) in two ordinary steps and conversely is reached from (0,0) in two, and the zero state has a loop. Group q steps into a block. For each possible block retain its q appended digits c₀,…,c_{q−1}, and add ∑cᵢ10ⁱ to a running coordinate in Z/mZ. Since 10ᵠ≡1 modulo m, consecutive block increments add as ordinary residues. This finite lifted multigraph is strongly connected. The zero state can be reached from or used to reach every digit pair in an integer number of blocks by padding with zeros at the zero end. Starting at (0,0) the four-digit excursion 2,1,0,0 returns to (0,0) and its increment 12 is a unit modulo m. Pad by zeros to a whole number of blocks. Repetition permits any residue change at that state. Zero blocks provide loops of length one in the lifted graph. Thus its adjacency matrix is primitive.

By Perron–Frobenius, the entries of the nth matrix power equal the product of positive left and right eigenvector entries times the leading eigenvalue to the nth power, with a relative error decaying exponentially. Both leading eigenvectors are invariant under simultaneous translation of the residue coordinate because that permutation commutes with the matrix and has finite order. Summing from (d,0) to (d,b) over initial digit pairs d therefore gives the same leading asymptotic for every residue b. These paths are exactly the closed digit-pair walks with the given residue on their appended words. A distinguished cyclic word gives exactly one closed pair walk. Indexing the appended word from the shifted position merely cyclically permutes the set of based words being counted. The order formula follows from v₁₁(10^(2k)−1)=1+v₁₁(k) by the elementary odd-prime lifting identity, since 100−1=99. If q divides t and Z is nonzero mod 11ʰ, its denominator Q−1 has valuation at least h and its rational ratio has a genuine pole. Applying the asymptotic first at fixed h and then letting h grow proves the claim along t=2·11ʲ.

The independent executable periodic.cpp counts all eleven residues exactly by a two-digit-state transfer recurrence through even length 18. It also builds the full actual minimum-pattern set by enumerating every cyclic input at lengths 2, 4 and 6. At width 4, 1,140 of 1,330 physically realizable envelopes have a pole. At width 6 the count is 47,196 of 54,001. The results count minimum patterns rather than their unequal numbers of input preimages.

## A cross-block check on the registered two-pump construction

More generally take a fixed synchronized input with several pumped blocks, each of width wᵢ. Absorb one full copy of each pump into an adjacent fixed block on the high side. Subsequent copies then meet the same terminal digit at every insertion. Give each inserted input digit the minimum with its immediately more significant neighboring digit. Top-to-bottom this is a periodic block of exactly wᵢ minimum digits, including its cyclic seam. Let Zᵢ be that block read in ordinary decimal order. Index pumps from low to high, let Jᵢ be the sum of pumping widths below i, and let bᵢ be the fixed number of digits below the block after the absorption. With X=10ᵏ the minima polynomial has the form

    C(X)=I(X)+∑ᵢ 10^bᵢ · Zᵢ/(10^wᵢ−1) · X^Jᵢ (X^wᵢ−1),

where I is a polynomial with integral coefficients contributed by fixed minimum digits. This convention records the edge crossing from each inserted block into the following fixed lower piece as part of the lower piece. It is fixed because the last digit of every positive number of copies is fixed and the initial copy was absorbed. The original word's most significant digit contributes no minimum digit.

Suppose the smallest 11-adic valuation v among the block coefficients 10^bᵢZᵢ/(10^wᵢ−1) is negative. Reduce the coefficients of that valuation to their units dᵢ modulo 11. The ordinary weight-zero face of F is, up to a nonzero scalar,

    ∑_{i at v} dᵢ X^Jᵢ (X^wᵢ−1).

Its smallest supported exponent cannot cancel, by choosing the lowest block of minimum valuation. All its summands vanish at X=1. A square up to scalar must therefore have a double root there. Its derivative at 1 gives the necessary cancellation

    ∑_{i at v} wᵢdᵢ = 0 mod 11.

For the registered two-block construction with equal even width w not divisible by 11, the denominator 10ʷ−1 has valuation one. Thus the cyclic minimum numerators for the two pumped words necessarily satisfy 10^{b₁}Z₁ + 10^{b₂}Z₂ ≡ 0 modulo 11. This also holds when both numerators are divisible by 11. In particular a pole in exactly one of the two words is impossible. When both have poles, the parity of b₂−b₁ determines whether their residues must be equal or opposite. The equations are necessary conditions on any proposed positive registered construction, independently of the numerical census.

The registered witness gives a stronger congruence at every even width, including widths divisible by high powers of 11. Write h=v₁₁(10ʷ−1), pᵢ=10^{bᵢ}Zᵢ, t=min(h,v₁₁(p₁),v₁₁(p₂)), and H=h−t, taking v₁₁(0)=+∞. Then

    v₁₁(p₁+p₂) ≥ h−floor(H/2) = ceil((h+t)/2).

Indeed use Y=(10ʷ)ᵏ in place of 10ᵏ. Both centered indices are linear in Y, either directly from the registered witness or by polynomial-square rigidity on this base. Returning to the seam Y=1 after absorbing one fixed copy gives two ordinary integer centered indices U(1), V(1). The minima with a denominator contribute exactly (Y−1)(p₁+p₂Y)/(10ʷ−1). All other coefficients in the norm are 11-integral. If H=0 the claim already holds from the definitions. If H>0 the numerator has a coefficient with valuation exactly t, since (Y−1) is primitive modulo 11 and p₁+p₂Y has a unit after removal of 11ᵗ. Consequently the Gauss valuation of F is −H. The summand valuations 1+2v(U) and 2v(V) have opposite parity, so v(U)≥ceil((−H−1)/2) and v(V)≥ceil(−H/2). These bounds hold for the linear coefficients U' and V'. Differentiating the identity at 1 gives F'(1)=22U(1)U'−20V(1)V' and hence v(F'(1))≥−floor(H/2). On the minimum side F'(1) is the sum of an 11-integral term and 160(p₁+p₂)/(10ʷ−1). This proves the assertion.

In particular 11^ceil(h/2) always divides p₁+p₂. When either block has a genuine pole, both must have the same pole order and their leading units must cancel at the seam. For h=1 this is the earlier residue check. When h=3 and either pᵢ is a unit it already requires cancellation modulo 121.

W125's CROSS_BLOCK.md already gives separate cross-block congruences for the actual input-digit and cyclic-difference numerators, and proves that the common denominator of the upper input/difference digit values is a perfect square, with the same property at the lower end. In particular when h=1 neither digit value can have an 11-adic pole on its own. The cyclic identity 10E≡11B−20Z modulo 10ʷ−1 for the input word B, cyclic-difference word E and cyclic-minimum word Z then precludes a pole for Z as well. At h=1 the earlier endpoint restriction is stronger than the cancellation condition above. We report the latter as a consequence expressed in adjacent minima, without claiming another eliminated registered width or an independent exclusion beyond all of W125's existing tests. The weighted-face argument and periodic-minimum exclusions above apply even when there are arbitrarily many pumps or a fixed polynomial index has arbitrary degree.
