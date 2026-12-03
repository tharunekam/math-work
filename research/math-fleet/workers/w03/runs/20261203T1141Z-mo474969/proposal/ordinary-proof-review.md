# Independent review of Spiga’s factorial inequality

The argument proves the inequality over its entire stated domain. This is a review of the ordinary mathematical proof. The Lean kernel check and the community registration process are separate.

Let \(a=a_0\), \(m=a_1\), and \(2\le p\le m\), with \(0\le a\le p-1\). For integers \(b\ge0\), let
\[
 F(b)=\frac{(a+pb)!}{a!\,b!},\qquad L_b=\log F(b).
\]
Every \(F(b)\) is positive, and \(F(0)=1\). For \(k\ge0\),
\[
 \frac{F(k+1)}{F(k)}
 =\frac{1}{k+1}\prod_{r=1}^{p}(a+pk+r)
 =p\prod_{\substack{1\le r\le p\\r\ne p-a}}(a+pk+r).
\]
The index \(p-a\) is an integer between 1 and \(p\), and its factor is \(p(k+1)\). Every remaining factor is positive and increasing in \(k\). This proves that \(\Delta_k=L_{k+1}-L_k\) is nondecreasing. The cancellation holds for \(a=0\) and for \(a=p-1\), where it removes the last and first factors respectively.

For \(0<b<m\), each of \(\Delta_0,\ldots,\Delta_{b-1}\) is at most every one of \(\Delta_b,\ldots,\Delta_{m-1}\). Summing these \(b(m-b)\) comparisons gives
\[
 (m-b)L_b\le b(L_m-L_b),
 \qquad L_b\le\frac bm L_m,
\]
because \(L_0=0\). The endpoint inequality is an equality at \(b=0,m\).

Set \(q=1/p\) and \(w_b=\binom mb q^b(1-q)^{m-b}\) for \(0\le b\le m\). These weights are positive. The exact finite-sum identity
\[
 \sum_{b=1}^{m} b w_b
 =mq\sum_{j=0}^{m-1}\binom{m-1}{j}q^j(1-q)^{m-1-j}
 =mq
\]
uses \(b\binom mb=m\binom{m-1}{b-1}\) and the binomial theorem. Thus
\[
 \sum_{b=1}^{m} w_b L_b
 \le \frac{L_m}{m}\sum_{b=1}^{m} b w_b
 = qL_m.
\]
Exponentiating gives exactly Spiga’s product inequality, since \(\exp(w_b\log F(b))=F(b)^{w_b}\). In particular the product starts at \(b=1\) as in the original question. The omitted binomial atom at zero contributes zero to the logarithmic sum. The coefficient on the right is \(1/p\) for every integer \(p\ge2\), with no primality assumption.

The original hypotheses even give strict inequality. There is at least one factor after cancellation because \(p\ge2\), so the successive log increments strictly increase. Since \(m\ge2\) and \(0<q<1\), the positive weight at \(b=1\) has a strict endpoint comparison. Only the non-strict claim is needed for the requested proof.

The author posted computational evidence. The primary page and its three comments contained no proof on December 3, 2026. The literature search did not locate this exact weighted inequality in print. The method uses classical facts about convexity and binomial coefficients. Mathematical priority and community approval remain unverified.

Source: https://mathoverflow.net/questions/474969/inequality-involving-factorials
