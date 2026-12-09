# Independent review of the denominator-three coefficient filters

The two reviewed arguments give necessary conditions for an infinite family with triangular indices $P(10^k)/3$. The first argument forces divisibility of the coefficients. The second reduces a specified two-positive-exponent case to a cubic in one monomial. They leave open both the existence of a surviving polynomial-square identity and the original A087597 infinitude conjecture. This review used ordinary mathematics and local sources. It performed no Lean or official checker run.

| Reviewed source | SHA-256 |
|---|---|
| [Coefficient filters](../fresh-positive/polynomial-coefficient-filters.md) | d2092a7490acb6fc02b98d43acde82bc4c9a0d2964b198dc9d56e5b1d7af424e |
| [Reduction to cubic support](../pell/two-exponent-cubic.md) | 81da51c119a5a3e7227b0eea0374aa631dd7c60c9502060657573d66e37ca8be |
| [W07 stable-block calculation](../construction/pinned-w07/review/multiscale-proof.md) | d89230e5c8f07db860b9050429546d0e157386fd48c744fcb2c64a1f91160354 |
| [Sparse square criterion](../pell/sparse-exponents.md) | 6f39a28ca5641dd16925cc923811b0783bc3195f6ee393b2a0df203009250a96 |

## Denominator-three coefficients

Let $P\in\mathbb Z[X]$ be nonconstant with positive leading coefficient and $3\mid P(1)$. The latter condition is equivalent to $3\mid P(10^k)$ at every positive exponent. Put $F=P(P+3)$ and $e=2\deg P$. The triangular input is $F(10^k)/18$. W07 gives an eventual output polynomial $Q$ with $100Q\in\mathbb Z_{\ge0}[X]$ and integral $Q(0)$. The coefficient proof assumes $1+8Q=R^2$ in $\mathbb Q[X]$. If the output is triangular on infinitely many exponents, the sparse-square lemma supplies the identity because $1+8Q(0)>0$.

**Edge at position $jk-2$.** For each internal index $0<j<e$, the first two digits below the block boundary are the first two fractional digits of $\gamma_j/18$, with the appropriate one-sided convention at a terminating value. This follows from the high-digit expression for the block at $j-1$; indices strictly inside the input avoid omission of a leading zero edge. For $\gamma_j$ even these digits agree, including the all-zero and all-nine representations selected at 0 and 1. For $\gamma_j$ odd the digits differ by five. The exceptional terminating half can be approached through either $0.5000\ldots$ or $0.4999\ldots$, both giving five. Since $10^k$ is even, $\gamma_j\equiv F_j\bmod 2$, including the negative-borrow correction in W07's definition. At large $k$ the other offsets contributing to coefficient $Q_j$ have weights at least $10^{-1}$; multiplication by 100 makes all their weights even. Thus $100Q_j\equiv F_j\bmod2$ for internal $j$.

Gauss’s lemma gives $5R\in\mathbb Z[X]$ from $(5R)^2=25+2(100Q)$. Modulo two its square equals 1, hence $5R\equiv1$ in $\mathbb F_2[X]$. Squaring $1+2S$ shows its square is 1 modulo four. Every internal $F_j$ is consequently even. The constant $F_0$ and the sum $F(1)$ are even since $n(n+3)$ is even for every integer $n$, which also forces $F_e$ even. In $\mathbb F_2[X]$ the identity $\bar P(\bar P+1)=0$ now forces $\bar P$ constant.

With all $F_j$ even, every $\gamma_j$ is even. The edge at each offset $-2$ vanishes or is absent at the very top. There is no claim that a nonzero edge involving a new artificial leading zero should be added. The W07 positions and integral $Q(0)$ therefore give $10Q\in\mathbb Z[X]$. Reducing $(5R)^2=25+20(10Q)$ modulo five forces every coefficient of the integer polynomial $5R$ to be divisible by five. Hence $R$ is an integer polynomial. Since $5R^2=5+4(10Q)$ one then has $R\equiv1\bmod2$, so $(R-1)/2\in\mathbb Z[X]$. In particular $2Q\in\mathbb Z[X]$ as well, because $2Q$ is the product of this integer polynomial and its successor.

**Edge at position $jk-1$.** Write $G=F/2$, $r_j=\gamma_j/2$. The units digit $b$ of block $j$ satisfies $9b\equiv G_j-r_j\bmod10$, so $b\equiv r_j-G_j\bmod10$. The leading digit of block $j-1$ is $r_j$, including $r_j=0,9$ under the endpoint convention. The absolute difference $|b-r_j|$ is therefore congruent to one of $\pm G_j$ modulo five. This is the only surviving edge in $10Q_j\bmod5$: the offset $-2$ has disappeared, and the nonnegative offsets acquire factors of ten. Since $5R^2=5+4(10Q)$, $5\mid G_j$ for each internal $j$.

Let $a$ be the leading coefficient of $P$ and $v=\deg P$. If $5\nmid a$, the polynomial $(2P+3)^2-4a^2X^{2v}$ is constant in $\mathbb F_5[X]$. Its factor $2P+3+2aX^v$ has degree $v>0$, forcing the other factor to vanish. Hence $P\equiv aX^v+1\bmod5$. This last conclusion, including the constant residue 1, genuinely uses $5\nmid a$.

**Additional restriction when $5\mid a$.** In this case $F_e=a^2$ also vanishes modulo five, so $P(P+3)$ is constant modulo five. If $\bar P$ had positive degree, $\bar P(\bar P+3)$ would have twice its positive degree. Thus $P$ is constant modulo five. Every positive-degree coefficient of $P$ is divisible by ten after applying the parity condition. This argument supplies no fixed residue for its constant coefficient. Together the two cases handle all leading coefficients, including decimal shifts, subject to the same square-identity hypothesis.

## Two-positive-exponent reduction

Take $P=aX^v+bX^u+c$ with $a>0$, $b\ne0$, and integers $v>u>0$. In addition to infinitely many simultaneous successes the source assumes the **plateau degree** $\deg Q=v+u<2v$. That degree is an independent hypothesis here. The two-exponent reduction does not by itself establish it for all leading coefficients or for any other pattern of support.

**Passing from output coefficients to input support.** With $C_i=[X^i]100Q$, the actual decimal groups from distinct $C_i$ are separated once $k$ exceeds all their digit lengths. Since $C_0$ is divisible by 100, its two formally negative offsets add no digits. Assign to each nonzero difference digit its actual sign from upper digit minus lower digit of the input. The signed group integer $E_i$ is nonzero precisely for $C_i\ne0$: at its lowest nonzero position the remaining units digit is one of $\pm1,\ldots,\pm9$. There are only finitely many possible sign choices, top and bottom digits, and offsets of the input length from $2vk$. They can all be fixed on one infinite subsequence.

For input digits $a_j$ and leading digit $h$, direct subtraction of the input from ten times itself gives $9m=h10^L-a_0-\sum_j(a_{j+1}-a_j)10^{j+1}$. Since $(2P+3)^2=72m+9$, the signed group multiplier in the proof is exactly $-80/100=-4/5$. The leading term at degree $2v$ and constant affect neither internal support nor cancellations between distinct internal indices. Equality at infinitely many powers is polynomial equality. Thus the internal support of $Q$ agrees with that of $(2P+3)^2$.

**Exponents in the square root.** Below $v$, every nonconstant supported exponent of this last polynomial is divisible by $u$. The formal square root through degree $v-1$ has the same divisibility property by induction, using its nonzero constant term. Its degree $(v+u)/2$ is strictly below $v$. Consequently the full root and its square belong to $\mathbb Q[X^u]$. If $v\ne2u$, the coefficient of the input square at degree $v$ is $4a(2c+3)\ne0$; when $v=2u$ divisibility is immediate. Hence $w=v/u$ is an integer, and after writing $Z=X^u$, $w+1$ is the even degree of a square. Thus $w\ge3$ is odd. The coefficients of $f=1+8Q$ at degrees $0,1,2,w,w+1$ in $Z$ are all strictly positive, by distinct input exponents and the nonnegative output coefficients.

**The Taylor gap.** Write $G=f_0+f_1Z+f_2Z^2$ and $g=\sqrt G$ with $g_0>0$. The actual square root of $f$ agrees with $g$ through degree $w-1$. With $d=(w+1)/2$, the inequality $d+2\le w-1$ holds exactly for odd $w\ge7$. Both coefficients $g_{d+1},g_{d+2}$ must vanish. From $2Gg'=G'g$, the recurrence is
$$
2f_0(j+1)g_{j+1}
= f_1(1-2j)g_j+2f_2(2-j)g_{j-1}.
$$
It propagates both zeros to all higher degrees. Then $g^2=G$ would give $\deg g\le1$, contradicting the actual root’s nonzero $g_d$. This includes the boundary case $w=7$.

For $w=5$, the required zero $g_4$ has numerator $-(4f_0f_2-f_1^2)(4f_0f_2-5f_1^2)$. The first factor makes $G$ a perfect linear square and forces $g_3=0$. When the second factor vanishes, the positive $f_0,f_1$ give $g_2>0$ and $g_3<0$, forcing the coefficient of $Z^5$ in the full square to be $2g_2g_3<0$. Both cases contradict the required coefficients. Only $w=3$ remains: the input polynomial has the form $aZ^3+bZ+c$. There is no existence or finiteness conclusion for that remaining cubic class.
