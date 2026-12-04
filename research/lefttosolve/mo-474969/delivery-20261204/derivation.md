# Spiga’s factorial inequality

Fix integers \(p\ge2\), \(0\le a\le p-1\) and \(m\ge p\). Write
\[
R_b=\frac{(a+bp)!}{a!\,b!},\qquad
q=\frac1p,\qquad
w_b=\binom mb q^b(1-q)^{m-b}\quad(0\le b\le m).
\]
Pablo Spiga’s question asks whether \(\prod_{b=1}^{m}R_b^{w_b}\le R_m^q\). It allows composite \(p\). Here \(a=a_0\) and \(m=a_1\). [Original question, July 13, 2024](https://mathoverflow.net/questions/474969/inequality-involving-factorials)

## The factorial bound

All \(R_b\) are positive, and \(R_0=1\). For every \(k\ge0\), expand the \(p\) consecutive factors between the two numerator factorials. Grouping the first factor with \(k+1\) from the denominator gives

\[
\frac{R_{k+1}}{R_k}
=\left(p-\frac{p-a-1}{k+1}\right)
  \prod_{j=2}^{p}(a+kp+j).
\]

The first factor is positive because it equals \((a+kp+1)/(k+1)\). It is nondecreasing in \(k\) because \(p-a-1\ge0\). Each remaining factor is positive and increasing. Thus the successive differences \(d_k=\log R_{k+1}-\log R_k\) are nondecreasing.

For \(1\le b<m\), every one of \(d_0,\ldots,d_{b-1}\) is at most every one of \(d_b,\ldots,d_{m-1}\). The mean of the first \(b\) terms is therefore at most the mean of all \(m\) terms. Telescoping and using \(\log R_0=0\) gives
\[
\log R_b\le\frac bm\log R_m .
\]
The same inequality holds with equality at both \(b=0\) and \(b=m\).

## The weighted product

For \(1\le b\le m\), \(b\binom mb=m\binom{m-1}{b-1}\). The binomial theorem gives
\[
\sum_{b=1}^{m} b\,w_b
= mq\sum_{k=0}^{m-1}\binom{m-1}{k}q^k(1-q)^{m-1-k}
=mq .
\]
Since \(0<q<1\), all the weights are positive. Multiply the factorial bound by \(w_b\), sum over the inclusive interval \(1\le b\le m\), and apply the first-moment identity to obtain
\[
\log\!\left(\prod_{b=1}^{m} R_b^{w_b}\right)
=\sum_{b=1}^{m}w_b\log R_b
\le\frac{\log R_m}{m}\sum_{b=1}^{m} b\,w_b
=q\log R_m .
\]
Exponentiating proves the claimed inequality for all the stated parameters. Positivity of every factorial ratio justifies the logarithms and real powers. At \(b=m\), the factor \((1-q)^0\) is \(1\). A \(b=0\) term would contribute the multiplicative identity because \(R_0=1\). Both extreme values of \(a\) are covered, including \(a=p-1\), where the first factor of the quotient above is constant. At \(p=m=2\), the last product in the factorial quotient has one factor.

## Correspondence with the Lean proof

The submitted proof takes a different grouping of the same factorial quotient. The term with \(j=p-a\) is \(p(k+1)\). Since \(1\le p-a\le p\), it cancels \(k+1\), leaving \(p\) times a product of positive, nondecreasing terms. In zero-based indexing this is the erased index \(p-a-1\) in \(\mathrm{stepFactor}\). The induction in \(\mathrm{chord\_of\_mono\_step}\) proves the cross-multiplied endpoint inequality, and \(\mathrm{binomial\_first\_moment}\) handles both inclusive endpoints. The final application uses \((1/p)^b=1/p^b\) and the commutativity of multiplication in the factorial argument.

The archived Lean receipt records an exact-type check and the axiom list for the full proposed theorem. The artifact hashes in the accompanying review match that receipt. The MathOverflow thread and the official Stack Exchange API showed zero posted answers on December 4, 2026. The authorship of any treatment elsewhere and the project’s admission and proof decisions are separate questions. [Question metadata](https://api.stackexchange.com/2.3/questions/474969?site=mathoverflow) · [Pinned Lean proof](https://github.com/tharunekam/math-work/blob/f8c48f00f8a2bf987d57770f508fb36366f513ee/research/math-fleet/workers/w03/runs/20261203T2157Z-foreground/proof/proofs/mo-474969.lean)
