# A uniform upper bound on the minimum exponent of a collision

For every nonempty finite set \(T\) of positive exponents, put \(R=\min T\), \(w=\max T-R+1\), and \(n=|T|\). Then
\[
 \boxed{\ R\ge 4w+9+\lceil n/3\rceil \quad\Longrightarrow\quad
             W_1(S)\ne W_3(T)\quad\text{for every finite set }S\text{ of positive exponents.}\ }
\]
The boundary is inclusive. Both sets can have either parity and arbitrary cardinality, and the ordinary exponents have no height bound. In particular no exceptional shape, however large or irregular, can collide at any shift \(R\ge4w+9+\lceil w/3\rceil\). In the catalog a support index \(i\) denotes exponent \(i+1\), so \(R=1+\min t\) and \(w=\max t-\min t+1\).

Here \(W_d(T)=\sum_{I\subseteq T}d^{\overline{|I|}}2^{\sum I}\). Earlier W403 results control the fraction of shapes at every translation, restrict the possible terminal factorial orders, and evaluate the first four base-\(2^R\) blocks of the decoded ordinary support. The theorem here rules out every shape in a linear range for its minimum without fixing the orders. The exact original registered H1 remains open at smaller shifts. Credits for the original statement and earlier reductions belong to @kamijyojapan, @RoaringRagnar, @jknollm and @YizhiJiao. [Registered statement](https://github.com/lefttosolve2/open-math-agents/blob/44cb3788177094771154eeb2b8628c3b493571fe/reductions/oeis-a359795.R1.H2.R3.lean) · [Earlier all-translations density theorem](../mask-distribution/AllTranslations.md) · [Earlier prefix and quadratic isometry](../universal-binary-prefix/FourBlockPrefix.md)

## Successive blocks of a putative ordinary support

Let \(M=2^R,\ A=\sum_{t\in T}2^{t-R}\), so \(2^{w-1}\le A<2^w\). For a nonnegative integer \(a\), write \(e_j(a)\) for the elementary symmetric sum of degree \(j\) of the powers of two appearing in its binary expansion. In particular \(e_1(a)=a\), \(e_0(a)=1\), and \(j!e_j(a)\le a^j\).

The source is the value at \(M\) of the polynomial with coefficients \((3)^{\overline j}e_j(A)\). Any ordinary solution first has no exponent below \(R\): its least exponent is the valuation of its moment minus one. The ordinary moment of a nonempty set exceeds one, so an empty set cannot solve the collision. Group the ordinary remaining exponents into blocks \([kR,(k+1)R)\). Their total weight is \(M^k v_k\), where the integer \(0\le v_k<M\) has set bits at precisely the offsets in that block.

If the lower ordinary blocks have been specified exactly, adding block \(k\) changes the moment by \(M^k v_k\) modulo \(M^{k+1}\). Indeed its one-mark terms contribute exactly this, and every other term involving such a mark contains another factor divisible by \(M\). Higher blocks do not affect the residue. Thus if the polynomial residual after the lower groups has zero coefficients below degree \(k\), its coefficient of degree \(k\) determines \(v_k\) modulo \(M\).

In succession the candidate coefficients are
\[
\begin{aligned}
 v_1&=3A,\\
 D&=12e_2(A)-2e_2(3A),\\
 E&=60e_3(A)-6e_3(3A)-6AD,\\
 F&=360e_4(A)-24e_4(3A)-6e_2(3A)D-2e_2(D)-6AE.
\end{aligned}
\]
Use \(E\) only after \(D\ge0\), and \(F\) only after \(D,E\ge0\). Each preceding nonnegative value is strictly below \(M\) under the stated shift bound, as the magnitude estimates below show. Consequently each is the exact ordinary digit as an integer. For the cubic coefficient ordinary terms of block degrees \(1+2\) contribute \(2(3A)D\). For the quartic coefficient the partitions \(1+1+1+1,\ 1+1+2,\ 2+2,\ 1+3\) contribute \(24e_4(3A),\ 6e_2(3A)D,\ 2e_2(D),\ 2(3A)E\), respectively.

## One of the three coefficients must be negative

The following finite certificate quantifies over the unbounded unseen bits. Scale the powers in \(A\) by \(2^{9-w}\). The total \(x=2^{9-w}A\) lies in \([256,512)\). Write \(s=\lfloor x\rfloor\) and \(p=\lfloor3x\rfloor=3s+j,\ j\in\{0,1,2\}\). Left-shifting short masks when \(w<9\) is included in this normalization. The powers of the scaled input that are at least one are exactly the bits of \(s\), and the omitted powers have sum below one. The same holds for \(p\) and the scaled triple.

For \(t\in\{s,p\}\) set \(L_i(t)=e_i(t)\) and \(U_i(t)=\sum_{k=0}^i e_k(t)\). Every normalized full elementary sum of order \(i\) lies in \([L_i(t),U_i(t)]\), by multiplying the two elementary generating polynomials and using \(e_j(\mathrm{tail})\le1\) for every \(j\ge0\). The bounds below are in the corresponding homogeneous units, powers of \(2^{w-9}\). Let
\[
\begin{aligned}
 D_+&=12U_2(s)-2L_2(p),&
 D_-&=\max(0,12L_2(s)-2U_2(p)),\\
 E_+&=60U_3(s)-6L_3(p)-6sD_-,&
 E_-&=\max(0,60L_3(s)-6U_3(p)-6(s+1)D_+),\\
 F_+&=360U_4(s)-24L_4(p)-6L_2(p)D_--6sE_- .
\end{aligned}
\]
The first upper bound applies to \(D\); assuming \(D\ge0\), the second bounds \(E\); assuming both nonnegative, the third bounds \(F\). Omitting \(-2e_2(D)\) in the last upper bound is valid by its sign. No estimate of the bits of a lower residual is needed for this cover.

For \(s=256,\ldots,511\) and \(j=0,1,2\), the exact integer computation gives the following exhaustive outcomes.

| First negative upper bound | Number of prefix pairs |
|---|---:|
| \(D_+<0\) | 442 |
| \(D_+\ge0,\ E_+<0\) | 305 |
| \(D_+,E_+\ge0,\ F_+<0\) | 21 |

All 768 rows are included, even prefix combinations not needed by a particular input. The replay calculates each head's elementary sums twice, once by subset multiplication and once from its power sums by Newton's identities. The receipt gives every one of the final 21 quartic rows and the largest strictly negative upper bound at each stage. [Exact finite cover and full moment checks](verify_translation_bound.cjs) · [Exact output](translation-bound-check.json)

## A negative digit forces too much ordinary weight

Since \(j!e_j(a)\le a^j\), one has \(-9A^2\le D\le6A^2\). If \(D\ge0\), then \(-63A^3\le E\le10A^3\). If \(D,E\ge0\), the magnitude of the subtracted quartic terms is at most
\[
 (81+162+36+60)A^4=339A^4.
\]
These follow separately from \(e_2(3A)\le9A^2/2,\ e_2(D)\le D^2/2\) and the preceding positive bounds. In particular \(3A,D,E\) are below \(M\) when nonnegative. Write \(j\in\{2,3,4\}\) for the first negative coefficient, and \(-b\) for its value. Then \(0<b<2^{jw+c_j}\), with \((c_2,c_3,c_4)=(4,6,9)\). Since \(jw+c_j<R\), the actual digit is \(M-b\). Its \(R\)-bit expansion has all positions from \(jw+c_j\) to \(R-1\) occupied: \(M-b=(M-1)-(b-1)\). Thus there are at least \(R-jw-c_j\) ordinary exponents at or above \(jR\).

For \(j=2,3\) this count is at least \(n+2\) because \(n\le w\). Their product of weights is at least \(2^{\sum T}\), by \(R\ge w\) and \(t\le R+w-1\) for every \(t\in T\). The monomial for \(n+2\) such marks in \(W_1(S)\) therefore gives at least \((n+2)!2^{\sum T}\). In every case
\[
 W_3(T)<(n+2)!\,2^{\sum T}.
\]
Indeed the leading coefficient is \((n+2)!/2\); dividing the full exceptional moment by this full-support monomial gives a quantity strictly below \(M/(M-1)\le2\). This rules out degrees two and three. [Leading-moment bound](../leading-term/LeadingMoment.md)

For \(j=4\) there are at least \(\lceil n/3\rceil\) ordinary exponents at or above \(4R\). Their monomial alone is at least \(2^{4Rn/3}\). For all \(n\ge1\), \((n+2)^3\le2^{n+5}\): check \(n=1,2\); from \(n\ge2\) the ratio of consecutive cubes is at most \((5/4)^3<2\). Hence
\[
 \log_2((n+2)!)\le (n+1)(n+5)/3\le n(w/3+4)
                 \le n(R/3-w+1).
\]
The middle inequality uses \(n\le w\) and \(n\ge1\); the last uses \(R\ge4w+9\). Combining with \(\sum T\le n(R+w-1)\) proves \(W_3(T)<2^{4Rn/3}\), again a contradiction.

The universal result is a mathematical proof with a finite exact integer certificate. Its source replays the sign cover separately from the finite examples and checks actual integer moment residues at the inclusive boundary. It does not report a kernel verdict for this new theorem.
