# Arbitrary supports in four separated exponent intervals

Let \(w\ge9,\ R\ge8w+8\). For each \(k=1,2,3,4\) take an arbitrary subset of \([kR,kR+w)\); assume the first subset contains \(R\) and \(R+w-1\). One may also add any finite \(H\subset[5R,\infty)\) with \(\sum H\le R^2/8\). For their union \(T\),
\[
 W_3(T)\ne W_1(S)
\]
for every finite set \(S\) of positive exponents. There is no parity condition, restriction on the number of runs, or bound on the ordinary exponents. Both remote and intermediate intervals can contain adjacent exponents. Original catalog indices use exponent \(i+1\). [Registered problem and earlier authors](https://github.com/lefttosolve2/open-math-agents/blob/44cb3788177094771154eeb2b8628c3b493571fe/reductions/oeis-a359795.R1.H2.R3.lean) · [Single-interval sign theorem](UniformTranslationBound.md)

## Four coefficients with additional source marks

Put \(M=2^R,\ L=2^w\), and let \(A,B,C,D\) be the nonnegative integer masks of source marks at weights \(M, M^2,M^3,M^4\), respectively, after removing that power of \(M\). The first satisfies \(L/2\le A<L\). The interval hypotheses imply \(B,C,D<L\). We shall permit the more general mass bounds
\[
 B\le L^2/512,\qquad C\le L^3/512,\qquad D\le L^4/512 .
\]
They hold for the four stated intervals because \(w\ge9\).

As in the single-interval proof, \(e_i(X)\) denotes the elementary symmetric sum of order \(i\) over the binary powers in \(X\). The ordinary first digit would be \(P=3A\). Conditional on all preceding residual digits being nonnegative, the next three ordinary digits would have unreduced values
\[
\begin{aligned}
 d&=12e_2(A)+3B-2e_2(P),\\
 e&=60e_3(A)+12AB+3C-6e_3(P)-6Ad,\\
 f&=360e_4(A)+60e_2(A)B+12e_2(B)+12AC+3D\\
  &\quad-24e_4(P)-6e_2(P)d-2e_2(d)-6Ae .
\end{aligned}
\]
The mixed source contributions at degree four arise from \(1+1+2,\ 2+2,\ 1+3,\ 4\) in block degrees. For example two first-block atoms and one second-block atom have rising-factorial coefficient \(3\cdot4\cdot5=60\). Any exceptional term from \(H\) has valuation at least \(5R\) and cannot affect these digits. The positive bounds \(d<7L^2,\ e<11L^3\) follow directly from \(i!e_i(A)\le A^i\) using the three mass bounds. All nonnegative preceding digits fit into their \(R\)-bit blocks.

## Universal sign certificate

Scale \(A\) by \(512/L\) and write \(s=\lfloor 512A/L\rfloor,\ p=\lfloor 3\cdot512A/L\rfloor=3s+j\). In these normalized units the second-, third-, fourth-degree source masses are bounded by \(\theta_2=512,\ \theta_3=512^2,\ \theta_4=512^3\), respectively. For \(t=s,p\), use the intervals \([L_i(t),U_i(t)]\) from the preceding proof, with \(L_i=e_i(t)\) and \(U_i=\sum_{h\le i}e_h(t)\). They enclose every normalized elementary sum of that input head with its entire unknown fractional tail.

For the quadratic upper bound add \(3\theta_2\) to the preceding \(D_+\). The old lower bound remains valid. For the cubic upper bound add \(12(s+1)\theta_2+3\theta_3\) to the old formula using the nonnegative quadratic lower bound. For the cubic lower bound use the updated quadratic upper bound inside \(-6(s+1)D_+\). For the quartic upper bound add
\[
 60U_2(s)\theta_2+6\theta_2^2+12(s+1)\theta_3+3\theta_4
\]
to the old formula using the updated nonnegative lower bounds. This uses \(12e_2(B)\le6B^2\). For upper bounds on the negative magnitudes, the new source terms may be discarded and the updated positive upper bounds used for the subtracted ordinary terms.

All \(256\cdot3=768\) exact rows close. Independent calculations of the head sums by subset multiplication and Newton identities yield the same entries.

| First strictly negative bound | Rows | Largest upper bound in these rows |
|---|---:|---:|
| Quadratic | 442 | −1096 |
| Cubic, assuming \(d\ge0\) | 302 | −1810884 |
| Quartic, assuming \(d,e\ge0\) | 24 | −4155583680 |

The three nonnegative upper bounds on negative magnitudes have maxima \(422830,\ 560636826,\ 110674822864\), below \(2\cdot512^2,\ 8\cdot512^3,\ 2\cdot512^4\). Therefore the first negative coefficient \(-b\), at degree \(k=2,3,4\), has \(0<b<2^{kw+c_k}\), with \(c_2=1,c_3=3,c_4=1\).

The required ordinary digit \(M-b\) has at least \(R-kw-c_k\) ones, all at absolute exponents at least \(kR\). At \(R\ge8w+8\) these counts are at least \(3R/4,\ 5R/8,\ R/2\), respectively. In every case the forced exponents total at least \(3R^2/2\). This reasoning also proves the following more general test. Under the displayed mass bounds, an arbitrary finite tail at or beyond \(5R\) is excluded whenever its complete exceptional support satisfies
\[
 \sum T+\log_2((|T|+2)!)\ \le\ 3R^2/2 .
\]

## Accounting for the full exceptional support

The four width-\(w\) bands have total exponent sum at most \(10wR+4w^2\le21R^2/16\). After appending \(H\), the total is at most \(23R^2/16\). As each appended exponent is at least \(5R\), the cardinality \(N\) of all exceptional marks is at most \(4w+R/40\le21R/40\).

Here \(R\ge80\), so \(N+2\le11R/20\) and \(\log_2 R\le R/10\). For the latter, put \(q=\lfloor R/10\rfloor\ge8\); \(2^q\ge10q+9\) by induction from \(q=8\), hence \(2^q\ge R\). It follows that \(\log_2((N+2)!)\le11R^2/200\). Using \(23/16+11/200=597/400<3/2\), the exceptional leading bound gives
\[
 W_3(T)<(N+2)!\,2^{\sum T}<2^{3R^2/2}.
\]
The product of the forced ordinary weights already reaches \(2^{3R^2/2}\), which proves the result.

The exact verifier recomputes all sign and magnitude bounds and checks 384 complete integer source moments with independently chosen upper bands, including 128 distant adjacent-pair tails. The finite proof covers all unknown source bits under the stated mass bounds. [Verifier](verify_four_bands.cjs) · [Exact output](four-bands-check.json)
