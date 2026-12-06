# A uniform upper bound on the minimum exponent of a collision

For every nonempty finite set \(T\) of positive exponents, put \(R=\min T\), \(w=\max T-R+1\), and \(n=|T|\). Then
\[
 \boxed{\ R\ge 4w+1+\min(\lceil5n/16\rceil,\lceil5w/32\rceil) \quad\Longrightarrow\quad
             W_1(S)\ne W_3(T)\quad\text{for every finite set }S\text{ of positive exponents.}\ }
\]
The boundary is inclusive. Both sets can have either parity and arbitrary cardinality, and the ordinary exponents have no height bound. In particular no exceptional shape, however large or irregular, can collide at any shift \(R\ge4w+1+\lceil5w/32\rceil\). In the catalog a support index \(i\) denotes exponent \(i+1\), so \(R=1+\min t\) and \(w=\max t-\min t+1\).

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

The positive upper bounds \(3A,\ D\le6A^2,\ E\le10A^3\) follow from \(j!e_j(a)\le a^j\) when the earlier coefficients are nonnegative. Each of these nonnegative digits is strictly below \(M\) when needed: \(R\ge4w+2\), \(w\ge2\) gives \(R\ge3w+4\), and at \(w=1,\ A=1\) the quadratic digit is already negative.

The same 768 interval rows give tighter bounds on a negative digit. In normalized head units upper-bound \(-D\) by \(2U_2(p)-12L_2(s)\). In the rows with \(D_+\ge0\), upper-bound \(-E\) by \(6U_3(p)+6(s+1)D_+-60L_3(s)\). In the rows where also \(E_+\ge0\), upper-bound \(-F\) by
\[
 24U_4(p)+6U_2(p)D_++D_+^2+6(s+1)E_+-360L_4(s).
\]
This uses \(2e_2(D)\le D^2\) in the original units, assuming \(D,E\ge0\). The respective maxima are exactly \(422830,\ 557475738,\ 97926078160\). These are strictly below \(2\cdot512^2,\ 8\cdot512^3,\ 2\cdot512^4\). Returning to original units, write \(j\in\{2,3,4\}\) for the first negative coefficient and \(-b\) for its value. Then \(0<b<2^{jw+c_j}\), with \((c_2,c_3,c_4)=(1,3,1)\).

When \(jw+c_j<R\), the actual digit is \(M-b=(M-1)-(b-1)\). Its \(R\)-bit expansion has every position from \(jw+c_j\) to \(R-1\) occupied. Thus there are at least \(R-jw-c_j\) ordinary exponents at or above \(jR\). For \(j=2\) this gives at least \(n+2\) marks. For \(j=3\) and \(w\ge2\), it gives at least \(w-1\) marks. For \(j=4\) there are at least \(q=\min(\lceil5n/16\rceil,\lceil5w/32\rceil)\) marks. These are all positive counts in their respective cases. In all cases
\[
 W_3(T)<(n+2)!\,2^{\sum T}.
\]
Indeed the full-support term is \((n+2)!2^{\sum T}/2\); dividing the moment by it gives less than \(M/(M-1)\le2\). [Leading-moment bound](../leading-term/LeadingMoment.md)

The \(j=2\) case is now excluded: choose \(n+2\) forced marks, each of exponent at least \(2R\). Their monomial is at least \((n+2)!2^{\sum T}\). For the remaining \(j\), first suppose \(n\ge4\). Distinct source offsets give \(\sum T\le n(R+w-1)-n(n-1)/2\). Also \((n+2)!\le2^{n(n-1)/2+n}\), by induction from \(6!=720\le1024\) at \(n=4\), using \(n+3\le2^{n+1}\). Therefore \(W_3(T)<2^{n(R+w)}\le2^{5Rn/4}\). For \(j=3\) the forced exponent sum is at least \(3R(w-1)\ge 5Rn/4\). For \(j=4\) also count the \(p_0=|\operatorname{bits}(3A)|\) first-block marks. Formula (1) of the ordered run-start theorem gives \(p_0=n+u-g\), with a distinct absent position for each of the \(g\) lost starts. Thus \(p_0\ge\max(0,2n-w)\). If \(q=\lceil5n/16\rceil\), then \(p_0+4q\ge5n/4\). If \(q=\lceil5w/32\rceil\), use \(4q\ge5w/8\) for \(n\le w/2\) and \(p_0+4q\ge2n-3w/8\) for \(n\ge w/2\). The product of the forced weights alone is at least \(2^{R(p_0+4q)}\ge2^{5Rn/4}\). [Exact run-start count](../ordered-run-starts/OrderedRunStarts.md)

For \(n=1\), the minimum and maximum give \(w=1,\ A=1,\ D=-4\), covered above. For \(n=2,3\), if \(j=3\) there are at least \(w-1\ge n-1\) marks at \(3R\) or above; if \(j=4\) at least one lies at \(4R\) or above. Their exponent sum is at least \((n+1)R\) in both cases. Here \(R-n(w-1)\ge8\) since \(w\ge n\) and \(R\ge4w+2\); hence \(W_3(T)<(n+2)!2^{n(R+w-1)}\le2^{(n+1)R}\). This proves the inclusive bound at every cardinality.

## Arbitrary low shape with a distant collection of exponents

Let \(B\) be any nonempty support with minimum \(R\), maximum below \(R+w\), and \(R\ge8w+8\). Let \(H\) be any finite subset of \([5R,\infty)\) with \(\sum H\le4R^2/3\). Then
\[
 W_3(B\cup H)\ne W_1(S)
\]
for every finite ordinary support \(S\). No parity, adjacency, run structure or fixed cardinality is assumed. The high exponents can include all adjacent marks in the registered problem.

Indeed every exceptional term using an exponent in \(H\) vanishes modulo \(M^5\). Therefore the universal sign cover and the first negative digit for \(B\) still apply to \(B\cup H\). For \(j=2,3,4\), respectively, that block has at least \(3R/4,\ 5R/8,\ R/2\) marks because \(2w+1\le R/4,\ 3w+3\le3R/8,\ 4w+1\le R/2\). Each of those marks has exponent at least \(jR\), so their total exponent sum is at least \(3R^2/2\) in all three cases, and their count is at least \(R/2\).

Write \(N=|B\cup H|\). The tail begins at \(5R\), giving \(N\le w+4R/15\le47R/120\). Since \(R\ge16\), the count of forced marks exceeds \(N+1\), hence is at least \(N+2\). On the other hand
\[
 \sum(B\cup H) \le w(R+w)+4R^2/3
 \le (9/64+4/3)R^2 <3R^2/2.
\]
Use the monomial of **all** these forced marks. Its factorial coefficient is at least \((N+2)!\) and its exponent sum exceeds the entire exceptional exponent sum, proving the strict contradiction. For example, with any prescribed low shape one may add a single adjacent pair at \(A,A+1\) for any \(A\ge5R\) with \(2A+1\le4R^2/3\); the statement permits more general finite tails under the same sum bound.

The universal result is a mathematical proof with a finite exact integer certificate. Its source replays the sign cover separately from the finite examples and checks actual integer moment residues at the sharpened inclusive boundary. It does not report a kernel verdict for this new theorem.
