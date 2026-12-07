# Exact ordinary prefix words for periodic exceptional supports of growing cardinality

**A concrete wide exclusion.** At every positive integer \(R\), the solid exceptional interval
\[
                  T=\{R,R+1,\ldots,4R\}
\]
has \(W_3(T)\ne W_1(S)\) for every finite set \(S\) of distinct positive exponents, without a cardinality or height bound. In particular, at every even \(R\), this gives the registered wide H1 instance with odd exceptional cardinality \(3R+1\) and an adjacent pair. The proof below calculates whole infinite progressions symbolically; numerical tests are additional checks.

**General method.** Fix any number \(D\ge2\) of layers. Let the minimum exponent be \(R(t)=a t+r>0\), where \(a\) is a positive integer, and let the input support consist of a fixed finite list of binary patterns repeated on intervals whose endpoints are integer affine functions of the positive integer \(t\). The support can have unbounded cardinality, width, and height. On finitely many effectively determined residue classes of \(t\), the **entire unique forced ordinary mask below \(D R(t)\)** is, for all sufficiently large \(t\), again a concatenation of fixed eventually periodic patterns on affine intervals. On each progression its cardinality is exactly affine and its exponent sum exactly quadratic (in the sense of degree at most one and two). The period or number of pieces need not be small.

One equivalent input representation on a residue class is a normalized exceptional mask \(A(2^t)\) that is a rational polynomial in \(2^t\), known to be a nonnegative integer there. The support is at the set bits of \(2^{R(t)}A(2^t)\). Geometric summation converts the periodic-block representation to this polynomial form after refining residue classes. Conversely the extraction argument below returns the periodic blocks from this polynomial. Fixed offsets, negative rational coefficients, nonzero intercept \(r\), and sparse terminal marks are allowed. This does not assume a fixed cardinality and is different from finite cluster decompositions for fixed \((|S|,|T|)\).

The method gives a finite calculation of any *specified fixed-depth* prefix count and sum test on an entire growing family. When it proves no exclusion at that depth, no absence conclusion follows. It does not say every rational phase or every choice of depth excludes every possible support.

## Extract an affine-length word from a rational polynomial

Write \(Z=2^t\). Let \(F(Z)\) be a rational polynomial taking 2-adically integral values on the current parameter progression. To extract the low \(a t+b\) bits, multiply by \(2^H\) so all coefficient denominators are odd and \(b+H\ge0\). Extract \(a\) full \(t\)-bit chunks followed by \(b+H\) fixed bits; then shift the result back \(H\) places. The lower \(H\) digits of the multiplied expression are zero. This deals with powers of two in the denominators without presuming individual coefficients are 2-adically integral.

For an odd-denominator rational \(q=n/d\), its next low bit is \(\epsilon=n\bmod2\) and its next state is \((n-\epsilon d)/(2d)\). This emits the 2-adic digits from low to high; negative rationals cause no problem. The numerator eventually belongs to the finite interval \([-d,0]\), after which the state is periodic. State zero or \(-1\) gives the constant zero or one word. In particular the outgoing carry after exactly \(t\) bits,
\[
 \operatorname{tail}_t(q)=\big(q-(q\bmod2^t)\big)/2^t,
\]
is constant after a finite threshold on each residue of \(t\) modulo the state period. The period of a nonintegral state divides the order of two modulo its odd denominator. The short initial transient is found by exact integer iteration.

In full chunk \(i\), apply this rule to its polynomial coefficient plus the outgoing carry from chunk \(i-1\). A missing coefficient means zero. Every such denominator divides the common odd coefficient denominator; thus only finitely many phase refinements are needed. The last partial chunk has constant length and is extracted directly from its state. Distinct chunks do not interact in any other way. This proves periodic-block closure for one extraction and gives a constructive procedure.

For the next calculation we need exact power sums, not just counts. Write
\[
 S_j(q)=\sum_{i\ge0}\epsilon_i\,2^{ji}\in\mathbf Q_2
\]
for the digit power-sum of the fixed rational \(q\). It is an ordinary rational: sum the finite transient, then a geometric series of ratio \(2^{j\lambda}\) for the repeating block of length \(\lambda\), using \(1/(1-2^{j\lambda})\). The power sum of the first \(t\) digits equals
\[
                   S_j(q)-Z^j S_j(\operatorname{tail}_t(q)).
\]
In chunk \(i\) multiply by \(Z^{ij}\). In the final partial chunk sum the finitely many bit weights explicitly. Divide by \(2^{jH}\) for the earlier shift. Consequently, on each retained phase, every fixed-order digit power sum is a computable rational polynomial in \(Z\).

## Recover successive genuine moment layers

Let \(W_d(U)=\sum_{I\subseteq U}(d)_{|I|}2^{\sum I}\) with the rising factorial. All weights are divisible by \(M=2^{R(t)}\). Suppose the actual ordinary prefix \(S_j\) below \(jR\) is already known and its moment equals the exceptional moment modulo \(M^j\). Start at \(j=1\) with the empty prefix. If the next word is the nonnegative \(R\)-bit mask \(Y_j\), expansion by the number of newly used marks gives
\[
 W_1(S_{j+1})\equiv W_1(S_j)+M^jY_j W_2(S_j)
              \equiv W_1(S_j)+M^jY_j\pmod{M^{j+1}}.
\]
Here \(W_2(S_j)\equiv1\bmod M\); two new weights have order at least \(M^{2j}\), and \(2j\ge j+1\). Thus
\[
       Y_j=\big((W_3(T)-W_1(S_j))/M^j\big)\bmod M.                       \tag{1}
\]
This constructs the unique prefix directly, independently of whether a finite full moment equality exists.

Modulo \(M^{j+1}\), both moments need only elementary symmetric terms of degrees through \(j\). Their coefficients are exact rational polynomials in \(Z\) on each phase: use the power sums from the extraction and Newton's identities
\[
 k e_k=\sum_{l=1}^k(-1)^{l-1}e_{k-l}\,p_l.
\]
For the entire normalized exceptional polynomial mask, truncate beyond any linear exponent bound exceeding its degree in \(Z\); the supplied input is nonnegative, and its coefficient-size threshold is explicit. The corresponding power sums are therefore exact, not just modular approximations. Multiplication by \(2^{R(t)}\) to restore the physical exponents just shifts polynomial degrees and rescales coefficients by a fixed rational.

After dividing the truncated moment difference by \(M^j=2^{jr}Z^{aj}\), one initially has a rational Laurent polynomial. **No negative degree can survive.** Combine equal powers first. If the smallest nonzero degree were negative, its 2-adic valuation would tend to minus infinity and would be strictly below every other term's valuation for all sufficiently large \(t\) in the phase. The whole expression would then cease to be 2-adically integral. This contradicts the already established moment congruence modulo \(M^j\). The executable checks the vanishing coefficients as exact rational identities before shifting. The extraction lemma now computes \(Y_j\) and all its required digit power sums. Translate them by \(jR\) and append the disjoint new bits to the saved prefix. Induct through \(j=D-1\).

On a resulting phase, each full chunk contains a fixed transient, a number of complete repetitions affine in \(t\), and a fixed residual part. Directly summing the counts and arithmetic progressions of positions gives the asserted affine cardinalities and quadratic exponent sums. Offsetting a chunk by an affine endpoint adds an affine multiple of its affine count to the exponent sum. The program's binomial-basis outputs are obtained from these exact block recurrences; three evaluations recover coefficients *after the degrees have been proved*, not by guessing them from a sample. A fourth checks the asserted degree. The independent numerical comparison uses conventional bit-by-bit moment decoding instead of the symbolic phase expressions.

## A six-layer certificate for the entire interval \([R,4R]\)

Take \(t=R\), \(A(Z)=2Z^3-1\). Its bits are all positions \(0,\ldots,3R\). Six layers require moments only through degree five. The exact recurrence splits into **60 residue classes**, each with period 60. Let \(C(u),E(u)\) be the count and exponent sum of the forced ordinary marks on a row and \(n(u),F(u)\) the exceptional count and exponent sum. The progression coordinate \(u\ge0\) counts steps of 60 beyond that row's certified start. Ten residue classes have a negative slope in \(C(u)-n(u)-2\); simply comparing cardinality would fail there. The exponent sum resolves them too.

For any actual ordinary support extending these forced marks,
\[
 W_1(S)\ge C!\,2^E,\qquad W_3(T)<(n+2)!\,2^F .
\]
The latter bound follows by factoring the exceptional top monomial: the sum of all positive reciprocal corrections is at most \((e-1)/(n+2)<1\) since the sum of distinct reciprocal weights at positive exponent positions is below one. It therefore suffices that
\[
 E-F\ \ge\ \max(0,n+2-C)\log_2(n+2).                                \tag{2}
\]
On a progression choose \(d_0,d_1\ge0\) with \(\max(0,n(u)+2-C(u))\le d_0+d_1u\), and \(L\) with \(n(u)+2\le2^{L+u}\), using \(2^u\ge1+u\). Subtract \((d_0+d_1u)(L+u)\) from \(E-F\). Each row's exact polynomial has nonnegative coefficients on \(1,u,\binom u2\). Across all rows, the respective minima of these three coefficients are **567, 10,694, and 11,276**. For example, in residue 6 the row starts at \(R=66\); the ordinary cardinality is \(201+178u\) against \(199+180u\) exceptional marks. The certified margin after the factorial allowance is
\[
                         8328+19375u+11276\binom u2 .
\]
Thus (2) holds on every symbolic tail.

The only positive minima not covered by those tails are \(R=1,\ldots,12,14\). For each of these thirteen the verifier computes the **entire exact integer** \(W_3(T)\). Starting with \(W_1(\varnothing)=1\), the next required exponent is the 2-adic valuation of the positive remaining difference; adding that mark increments \(W_1\) by \(2^e W_2(\text{prefix})\), with odd cofactor. A skipped lower bit cannot be repaired by a higher one. All thirteen search paths overshoot, in 268 forced insertions altogether; the largest target has 1,691 bits. This completes every \(R\), including the small parameters that do not yet have their eventual periodic state.

## Replaying and interpreting the evidence

The [standalone JavaScript implementation](verify-symbolic-periodic-layers.cjs) uses BigInt rational arithmetic, exact power-series carries, and the elementary moment expansion. [The complete receipt](symbolic-periodic-layers-check.json) contains all 60 phase polynomials, all factorial allowances and their certifying coefficients, and every finite remainder. Run with Node and compare stdout byte-for-byte to the receipt. Three parameters on each of the 60 rows were additionally re-decoded directly modulo \(2^{6R}\), checking the actual count and sum on both sides, for 180 separate comparisons of whole input pairs. Five other fixtures exercise alternating and seven-position periods and a negative affine cutoff intercept; 104 full power sums are independently compared against actual integer digit sets. The configurable demonstration raises an error on an individual cycle above 60,000 or if no nonnegative margin is found in 1,000 candidate starts. These resource guards do not return an exclusion and were not reached in the six-layer interval proof.

The original registered question is due to @kamijyojapan and the moment formulation to @RoaringRagnar. This extends the verified [four-word prefix](FourBlockPrefix.md) and the [wide alternating transport](../alternating-suffix/WideAlternatingSuffix.md) to any fixed number of layers and any of the stated affine periodic families. The descent reviewer independently audited the symbolic divisibility, phase stability, and carry propagation. This is an exact mathematical certificate for the stated infinite family, not an original Lean checker receipt for the full unrestricted H1 or H2.
