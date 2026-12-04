# Independent review of bounded Pell and rational-chart searches

For positive, pairwise distinct integers $a,b,c$, the continued-fraction search is exhaustive through its stated $x$-bound whenever its row has status `exhausted_to_bound`. The three combined result files cover all 105 triples in `inverse105-input.tsv` through $10^{85}$. Of the 13 triples in `cf-published120.json`, 12 have a completed search through $10^{120}$ after including the follow-up. The remaining triple is $(1,119191,1183924204)$. For the inverse coefficient search, 570 of 637 anchor pairs ran to completion and 67 crossed the cost cutoff.

## Reduction and enumeration

Let $k$ be the squarefree part of $cx+1$. If the three-factor product is square, the squarefree part of $(ax+1)(bx+1)$ also equals $k$. Every prime dividing $k$ divides $c-a$ or $c-b$, since it divides two linear factors and no prime dividing $c$ divides $cx+1$. The enumerated classes include every such $k$. Each local congruence is a necessary condition. Writing $U=2abx+a+b$ and $V=2\sqrt{(ax+1)(bx+1)/k}$ gives $U^2-abkV^2=(b-a)^2$. The reverse pass enforces even $V$, the exact residue of $U$, and the squareclass of $cx+1$, then checks the full product using integer square root.

For $D,N>0$ and nonsquare $D$, choose the convergent $p/q$ of $\sqrt D$ with $q\le V<q_{\rm next}$. Successive convergent vectors give an integral basis, so $(U,V)=r(p,q)+s(p',q')$. The determinant gives

$$
|s|=|qU-pV|
\le q\,N/(U+V\sqrt D)+V|q\sqrt D-p|
<N/(2\sqrt D)+1.
$$

The integer search bound $1+\lfloor N/(2\lfloor\sqrt D\rfloor)\rfloor$ therefore suffices. With $A=p^2-Dq^2$, $B=pp'-Dqq'$, and $C=p'^2-Dq'^2$, the unimodular determinant gives $B^2-AC=D$. Hence $(Ar+Bs)^2=Ds^2+AN$. The code checks both signs of $s$ and of the square root, and tests divisibility by nonzero $A$. It retains only the correct denominator interval and $0<U\le U_{\max}$. The initial preceding convergent is $1/0$, and consecutive denominators equal to 1 delimit an empty interval. For square $D=h^2$, the positive factors $U-hV<U+hV$ of $N$ give all solutions by exact parity and divisibility checks. The positive input domain excludes zero $D$ or $N$.

I checked 220 additional small norm instances, including nonsquare norms and small endpoint bounds, against direct enumeration. I also compared every triple $1\le a<b<c\le12$ through $x=103$ with a direct square test, giving 220 matching full searches. The reported `total_cf_inner_bound` is used as a preflight cost score; it does not count executed loop iterations. The bounded computation supplies no conclusion about $x$ above the reported limit.

## Rational charts

For three oriented finite roots $r_i$ and a candidate origin $q>\max r_i$, primitive positive integral coefficients are $a_i=\Delta/(q-r_i)$, where $\Delta$ is the least common multiple of the three positive rational differences. A selected abscissa $z_i=q+\Delta x_i$ satisfies $z_i-r_{\min}=(q-r_{\min})(1+a_jx_i)$. Here $r_j=r_{\min}$. The common rational gcd $g$ of the shifted abscissas thus exceeds the root spread, and $q=r_{\min}+g/n$ for a positive integer $n$. This justifies the clique test and the origin enumeration. Repeated gcd values can be scanned once because the candidate test uses the whole point pool. The final integer-square substitution handles any twist introduced by changing charts.

The Cremona conversion uses $X=4x$, $Y=4(2y+a_1x+a_3)$, yielding $Y^2=X^3+b_2X^2+8b_4X+16b_6$. Missing rational roots, an omitted point from the supplied pool, a capped gcd window, or an unsearched bin restrict any negative conclusion. A positive control with $(1,5,26)$ recovered all five known witnesses after applying $x\mapsto7/3+(5/7)/(x+1/26)$, treating the old point at infinity as a finite branch and preserving all three new finite roots.

Reviewed source SHA-256 values are `fb34da4f1bb62cdfb182b50df3139df786e9439f259b3c2cfc622c86310b2a95` for `cf_pell.py` and `34a25fe30d1371aaf6fafc4a623671b5e4584365707e9900a65c40a732b93b71` for `fixed_pell.py`. No new Lean proof or canonical filing is implied by either computation.
