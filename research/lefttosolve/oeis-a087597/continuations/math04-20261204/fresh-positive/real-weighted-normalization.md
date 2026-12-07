# Fractional divisibility bounds from the leading coefficient

Let \(P,S\in\mathbb Z[X]\) give a genuine denominator-three plateau identity. Set \(d=\deg P>0\), write \(a=[X^d]P\ne0\), and let \(a_0\) be the units digit of the input. The signed and unsigned polynomials satisfy
\[
 E=-a_0-P(P+3)/2+(a^2/2)X^{2d},\qquad B=5S(S+1).
\]
For \(0\le\delta<2\) define
\[
 H_\delta={1\over d}\min\left(v_2(a),\ v_5(a)+{1+\delta\over2}\right).
\]
For every coefficient index \(i\ge0\), with \(v_p(0)=+\infty\),
\[
\begin{aligned}
 v_2(P_i)&\ge iH_\delta,&v_5(P_i)&\ge iH_\delta-(1+\delta)/2,\\
 v_2(S_i)&\ge iH_\delta-1/2,&v_5(S_i)&\ge iH_\delta-1-\delta/2.
\end{aligned}
\]
The same bounds hold in the limit \(\delta=2\). To optimize each prime individually, use \(\delta=2\) for two and \(\delta=0\) for five. The actual valuations are integers, so every finite lower bound may be rounded up. These restrictions supplement the [integral decimal normalization](decimal-scale-normalization.md). They neither construct a polynomial identity nor exclude all identities.

## Decimal input to the valuation argument

For each index, \(E_i,B_i\) are zero together or arise as signed and unsigned digit-jump words. In a nonzero pair their first nonzero digits occur at the same position \(t\). After deletion of those \(t\) zeros,
\[
     E_i/10^t\equiv \pm B_i/10^t\pmod {20}.
\]
Indeed choose the sign of the lowest jump; each higher discrepancy between signed and unsigned digits is even, and each higher position contributes a multiple of ten. The units digit of the shortened unsigned word lies in \(1,\ldots,9\), and \(t=\min(v_2(E_i),v_5(E_i))\). [Signed-word facts](quintic-complete-obstruction.md)

Consequently the two ordered pairs
\[
    (v_2(E_i),\ v_5(E_i)+\delta),\qquad
    (v_2(B_i),\ v_5(B_i)+\delta)
\]
have the same minimum and the same set of primes attaining it for \(0\le\delta<2\). If \(v_2(E_i)<v_5(E_i)\), both shortened units digits are odd multiples of five. Two uniquely minimizes in both pairs. If the valuations of \(E_i\) are equal, the shortened words are both prime to ten, so their valuations agree at both primes. If \(v_2(E_i)>v_5(E_i)=t\), both shortened units digits are even and not multiples of five. Congruence up to sign modulo four gives either \(v_2(E_i)=v_2(B_i)=t+1\) or both two-valuations at least \(t+2\). In the latter case five uniquely minimizes for \(\delta<2\). This establishes the claim, including ties when \(\delta=0\) or \(1\).

For real \(h\) put \(w_p(F)=\min_i(v_p(F_i)-ih)\), with \(w_p(0)=+\infty\), and set \(\delta_2=0,\ \delta_5=\delta\). Subtracting \(ih\) from both entries preserves the pairwise results at index \(i\). Taking the minimum over coefficients preserves the overall minimum and its attaining-prime set: the latter is the union of the coefficientwise attaining-prime sets at indices achieving the overall minimum. Hence
\[
 \min_p(w_p(E)+\delta_p)=\min_p(w_p(B)+\delta_p)
\]
with the same attaining primes. Only nonzero coefficients affect finite minima.

## Proof of the bounds

The case \(H_\delta=0\) follows from integrality. Otherwise fix irrational \(0<h<H_\delta\). On a nonzero rational polynomial each \(w_p\) has a unique minimizing coefficient, as distinct slopes can tie only at rational \(h\). In a product, the product of these unique terms has strictly smaller weight than every other multiplication term. Its coefficient cannot cancel. Thus \(w_p(FG)=w_p(F)+w_p(G)\). The usual minimum inequality holds under addition, with equality when the weights differ.

Both corrections \(-a_0\) and \((a^2/2)X^{2d}\) in \(E\) have weight, after adding \(\delta_p\), at least \(-1\) at each prime. At two this uses \(dh\le v_2(a)\); at five it uses \(dh\le v_5(a)+(1+\delta)/2\). Write \(\alpha_p=w_p(P),\ \beta_p=w_p(S)\). If \(\alpha_2<0\), the product term in \(E\) has weight \(2\alpha_2-1<-1\) at two. If \(\alpha_5<-(1+\delta)/2\), the same term at five has weight \(2\alpha_5+\delta<-1\) after adding \(\delta\). In either case the product term dominates the corrections at that prime.

Suppose the overall minimum for \(E\) is less than \(-1\), and take an attaining prime \(p\). Then \(\alpha_p<0\), since otherwise the product term could not produce a weight below \(-1\). The corrections at \(p\) have strictly larger adjusted weight. The same prime attains the same overall minimum for \(B\), forcing \(\beta_p<0\). The corresponding product valuations therefore give
\[
       2\alpha_p-v_p(2)=2\beta_p+v_p(5).
\]
Writing the two minimizing coefficients of \(P,S\) at \(p\) explicitly gives \(2(A-C-(i-k)h)=1\) for integers \(A,C,i,k\). If \(i=k\) the left side is even; otherwise it is irrational. Both are impossible.

It follows that the overall minima for \(E,B\) are at least \(-1\). The two small-\(\alpha\) cases above are excluded, so \(\alpha_2\ge0\) and \(\alpha_5\ge-(1+\delta)/2\). If \(\beta_2<-1/2\) then \(w_2(B)=2\beta_2<-1\); if \(\beta_5<-1-\delta/2\) then \(w_5(B)+\delta=2\beta_5+1+\delta<-1\). Thus both displayed bounds on \(\beta_p\) hold as well. Each coefficient individually satisfies the resulting inequalities with \(h\). Let irrational \(h\) tend to \(H_\delta\), then let \(\delta\) tend up to two for that endpoint. No assertion about equal attaining-prime sets at \(\delta=2\) is needed.

In particular, write a primitive leading coefficient as \(a=\pm 2^c10^j\) with \(c\in\{0,1,2\}\). The simpler four bounds at slope \(j/d\), namely \(0,-1/2,-1/2,-1\) added to \(ij/d\) in the displayed order, already follow by setting \(\delta=0\) since \(H_0\ge j/d\). The stronger values of \(H_0,H_2\) also retain the difference between the two leading prime valuations. The proof uses ordinary mathematics and no formal checker.
