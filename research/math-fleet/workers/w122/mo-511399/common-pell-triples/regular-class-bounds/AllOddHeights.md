# Two adjacent binary-square inputs at every odd height h≥9

For each odd integer h≥9, all sufficiently large eligible parameters T of ResonantSquareHeight.md have exactly two positive integral inputs in the binary-square sector. They are the two prescribed adjacent inputs. Here x belongs to the sector when (1+Ax)(1+Ex) and (1+Ax)(1+Ex)(1+Cx) are both squares. At every odd h≥13 the explicit uniform condition
\[
T>(10h)^{10\,000\,000h^2}
\]
suffices. For h=9,11 the proof likewise gives an effective threshold by computations with specified rational polynomials. No restriction is made on the height of x. The eligible T satisfy T>1 and T²≡1+4h² modulo h⁴.

## A real test for the polynomial at a signed Pell index

Put H=h², B=(H−1)/2, g=2hB, t=h/B, z=N=2B²A−1 and j=−(h+1)/2. In the original notation
\[
 a=t(z+1),quad b=(z-1)/t,quad
 P_{s+1}=2zP_s-P_{s-1},quad P_0=1,quad P_1=z+a.
\]
Set xₛ=(Pₛ²−1)/A and write Fₛ=1+Cxₛ. Every input in the sector is some xₛ, and membership reduces to Fₛ being an integer square. The zero index gives zero. The known identities at j and j+1 give integer squares.

Specialize first to the real point a=b, which is obtained by z=(1+t²)/(1−t²). This gives a real T since T²=1+H(z+1)/(2B²). With q=(1+t)/(1−t)>1 we have a=(q−q⁻¹)/2 and Pₛ=qˢ. From (Pⱼ+Pⱼ₊₁)²=agC+2(z+1) we obtain
\[
 F_s=1-\frac{4q}{(q-1)^2}(1-q^{-h})(q^{2s}-1).
\]
For s≥1 the subtracted quantity is at least 4(q+1)>1. Thus Fₛ takes a negative real value and cannot be a polynomial square for any positive index s.

For negative s use z=cos(2y), with 0<y<π/2, again giving a real T. Define
\[
 R_m(y)=\cos(my)+t\cot(y)\sin(my).
\]
The recurrence for Pₛ gives Pₛ=R₂ₛ. Adding the angle formulas at j and j+1 gives Pⱼ+Pⱼ₊₁=2cos(y)R₋ₕ. Consequently
\[
 F_s=1+\frac{(R_{-h}^2-1)(R_{2s}^2-1)}{t^2\cos^2 y}.
\]

Assume h≥1001, and put n=max(h,−2s), k=min(h,−2s). These frequencies have opposite parity. If k=n−1 the two signed possibilities are precisely j and j+1. Otherwise 0<k<n−1. We will find y with Fₛ<0.

For an integer l with y₀=πl/n in [π/40,π/2), set φ(y)=arctan(t cot y). Continuity gives some y in [y₀−π/(2n),y₀] with ny+φ(y)=lπ. At this y, R₋ₙ²=1+d², where d=t cot y. If Fₛ were nonnegative on the whole interval, its formula would imply
\[
 (1+d^2)\cos^2(ky+\phi)\ge\cos^2y.
\]
Here y>1/14 and 0<φ≤d<t/y<0.029. The identity ky+φ=ky₀+(1−k/n)φ and the fact that the absolute derivative of cos² is at most one yield
\[
 D_l=\cos^2(ky_0)-\cos^2(y_0)\ge-d^2-\phi>-0.030 .
\]
We used y≤y₀≤π/2 in comparing cos²y and cos²y₀.

Reflect l to n−l. This controls the same difference at every grid point except fewer than 0.054n of l=0,…,n−1, including the midpoint if present. Thus the average negative part of D is at most 0.084. On this grid the characters with frequencies ±k and ±1 are disjoint. Orthogonality applied to Dₗ=(cos(2πkl/n)−cos(2πl/n))/2 gives mean zero and mean square at least 1/4. The norm of the first cosine increases if 2k=n. Since |Dₗ|≤1, the mean negative part is half the mean absolute value and is at least 1/8. This contradiction proves that Fₛ takes a negative real value. In particular for all odd h≥1001 the only nonzero signed indices whose polynomial can be square are the two adjacent ones. This polynomial conclusion imposes no bound on s.

## Bounding the possible specialized indices

EffectiveRegularBounds.md gives |s|<80(h+1) on every eligible fiber for h≥13. At every odd 13≤h≤1001 the corresponding finite list of nonadjacent polynomials already has a nonsquare residue at T₀=1+2h². Combined with the preceding argument, for every h≥13 all the nonadjacent indices in the required finite list have nonsquare polynomials.

For h=9,11 put N₁=HEC. With h fixed, A and E have degree two in T, C has degree 2h, and all have positive leading coefficient. Indeed P₋ᵣ has degree 2r with nonzero leading coefficient by the signed recurrence (its initial leading coefficient is that of z−a and 0<t<1). The identity for (Pⱼ+Pⱼ₊₁)² gives the degree and leading sign of C. Thus (N₁/(20E⁹))ᴶ≥2N₁² for every sufficiently large T when J=21 for h=9, or J=9 for h=11. The strict comparisons of degrees in T are 42>40 and 54>48. The inequality also implies N₁>20E⁹. An effective threshold is obtained by the ordinary positive-root bound for the polynomial after clearing denominators.

As in EffectiveRegularBounds.md, the explicit simultaneous approximation exponent obeys 2−λ≥log(N₁/(20E⁹))/log(2N₁²)≥1/J. The bound for the common denominator gives q<C^(13J) for large T, since H,g,A,E,260<C. Consequently x<C^(26J). Combining α^{2|s|}≤16E²(1+Ax)<C^(26J+4) with C<α^(h+1) gives |s|<(13J+2)(h+1). These bounds are 2750 and 1428. The accompanying program checks at T₀=1+2h² that every nonadjacent index in the respective ranges fails a square-residue test. It rejects 5,496 indices at h=9 and 2,852 at h=11, using primes at most 103 and 107, respectively. It verifies the three known indices at every prime used.

For every s≠0, Fₛ(T) is a rational polynomial of even degree and square rational leading coefficient. The proof of this fact and the polynomial-part estimate are in EffectiveRegularBounds.md. Each of the finitely many nonsquare polynomials can therefore take square values at only finitely many positive integral T, with an effective bound. This completes the fixed-h result.

## One explicit uniform threshold

Here h≥13. We give coarse constants to exhibit the dependence on h. Let m=|s|<80(h+1), r=|j|=(h+1)/2. For a polynomial use the sum of the absolute values of its coefficients as its norm. Both signed Pell matrices have entries with common denominator D=h⁴, degree ≤2 and maximum row sum of numerator norms at most h⁹. This follows directly from A=(T²−1)/h², E=(B²(T²−1)−h²)/h⁴, a=gA, b=gE and N=1+2HE. Thus Pₛ has denominator Dᵐ and numerator norm ≤h^(9m). When an integer polynomial of degree e is divisible by T²−1, the norm of its quotient is at most (e+1) times the original norm, by summing coefficients of each parity.

Use xₛ=h²(Pₛ²−1)/(T²−1) and C=h²[(Pⱼ+Pⱼ₊₁)²−2(N+1)]/[g²(T²−1)]. The divisions by T²−1 are exact: at A=0 one has N=−1, a=0 and Pₛ=(−1)ˢ. Using the preceding bounds, xₛ admits a common denominator and numerator norm each ≤(10h)^(19m+5). For C the corresponding bound is (10h)^(19r+10), including g² in its denominator. In particular Fₛ has a common positive denominator D₀ and integer numerator with the larger of D₀ and its coefficient norm ≤M=(10h)^(2000h). Its degree 2d satisfies d≤2(m+r)<180h.

Here is the explicit polynomial-part estimate. Write A₀ for the leading coefficient of D₀F, and let Q be the polynomial part of √F at positive infinity. The leading coefficient of Q is rational with numerator and denominator at most M, since its square is A₀/D₀. In the truncated binomial expansion through degree d the denominator of the jth binomial coefficient for exponent 1/2 divides 4ʲ, by the Catalan formula. The remaining normalized coefficients have common denominator A₀ and total norm at most M. Therefore Q has common denominator D_Q≤M(4M)^d and coefficient norm ≤M(1+M)^d. The latter follows by expanding each power through d and summing their norms. The polynomial F−Q² is nonzero of degree at most d−1. Its largest positive real root is at most 1+D₀D_Q²(M+‖Q‖²), by the integer polynomial root bound. Beyond 2M‖Q‖, Q(T)≥T^d/(2M). For larger T this gives
\[
 |\sqrt{F(T)}-Q(T)|\le 2M(M+\|Q\|^2)/T
\]
whenever F(T)≥0. Thus every integer T>(10M)^(8(d+1)) lies beyond all roots and gives a positive difference in absolute value smaller than 1/D_Q. An integer square is impossible there. Finally (10M)^(8(d+1))<(10h)^(10000000h²) by the displayed bounds on M and d. This proves the uniform threshold.

W122 supplied the resonant family and the signed Pell orbit. W100 derived the real specialization, phase estimate, uniform bound and h=9,11 extension. W403 independently checked the discrete phase argument.
