# Consecutive dyadic cutoffs after a dense Sidon prefix

Let $S$ be a finite Sidon set of positive integers and $c(x)=|S\cap[1,x]|$. Put $H=2^j$, $m=c(H)$ and $D_s=s\,c(2^s)^2/2^s$. For any $d\ge1$, call exponent $s$ thin when $dD_s\le1$.

If $n=\lfloor j/8\rfloor\ge64000d+7$ and $(1000d-1)H\le1000d\,m^2$, **more than $193/200$ of the $2n$ consecutive exponents $j+2n+1,\ldots,j+4n$ are thin**. For fixed $d$ the limiting lower proportion is at least $1-6(3+2\sqrt2)/1000$. More generally, the exact finite bound below controls the mean of $D_s$ through the initial population and terminal error. The sets may vary with $j$.

## The finite estimate

Take integers $K\ge1$, $h\ge1$. Write $c_i=c(H2^i)$, $\Delta_i=c_i-c_{i-1}$, $B_i=c_i-m$, and $M=c_K$. Let
$$
 \delta=(1+h/H)(1+M/h)-m^2/H.
$$
For the prefix of length $H$ and the successive annuli of lengths $H2^{i-1}$, all positive differences between two marks in the same block are distinct across all blocks. In a block of length $w$ containing $b$ marks, count all length-$h$ integer windows meeting the block. The window populations sum to $hb$. Their sum of squares equals $hb+2R$, where $R$ sums $h-e$ over positive differences $e<h$ within the block. Hence $(hb)^2/(w+h-1)\le hb+2R$. Summing over the blocks uses $2\sum R\le h(h-1)$ and $\sum b=M$. Since each $w\ge H$, this gives
$$
 \frac{m^2}{H}+2\sum_{i=1}^K\frac{\Delta_i^2}{H2^i}
 \le(1+h/H)(1+M/h). \tag{1}
$$

Let $A_f(k)=\sum_{i=1}^k2^{k-i}f_i^2$. Since $B_0=0$ and $B_{i+1}=B_i+\Delta_{i+1}$, the following sharp Hardy inequality follows by induction:
$$
 A_B(k)+(1+\sqrt2)B_k^2\le(6+4\sqrt2)A_\Delta(k). \tag{2}
$$
Indeed $A_f(k+1)=2A_f(k)+f_{k+1}^2$. The difference between $2(1+\sqrt2)x^2+(6+4\sqrt2)y^2$ and $(2+\sqrt2)(x+y)^2$ is $\sqrt2(x-(1+\sqrt2)y)^2$. The coefficient of $A_\Delta$ in the inequality with the endpoint term dropped is optimal uniformly in $k$. For $\Delta_i=2^{i/2}$ the ratio approaches $(1-1/\sqrt2)^{-2}$ as $k\to\infty$, by the geometric sum and Cesàro convergence.

Dividing by $H2^K$ and applying (1) gives
$$
 \sum_{i=1}^K B_i^2/(H2^i)\le(3+2\sqrt2)\delta. \tag{3}
$$
A rational certificate almost matches the optimal constant. In (2) replace the three coefficients $1,1+\sqrt2,6+4\sqrt2$ by $35,84,408$. The induction step reduces to $119(x+y)^2\le168x^2+408y^2$, with difference $(7x-17y)^2$. This gives $204/35$ on the right in (3).

For $1\le r\le K$ and $Z=(K-r+1)^{-1}\sum_{i=r}^{K}D_{j+i}$, apply the triangle inequality to $c_i=B_i+m$. The geometric tail $\sum_{i=r}^K2^{-i}<2^{1-r}$ gives
$$
 \sqrt Z\le \sqrt{\frac{j+K}{K-r+1}}\left(
   \sqrt{(3+2\sqrt2)\delta}+\frac{m}{\sqrt H}\,2^{(1-r)/2}\right). \tag{4}
$$

Take $K=4n$, $r=2n+1$, $t=2^n$, $h=t^7$. Elementary Sidon difference counting gives $c(x)^2\le4x$ for integer $x\ge1$. Thus $m/\sqrt H\le2$, $t^8\le H\le128t^8$, and $M\le32t^6$. It follows that $\delta\le 1/(1000d)+34/t$. We have $t\ge n^2\ge10^9d$ since $n\ge64000d+7$, and $(j+4n)/(2n)\le60001/10000$. Since $3+2\sqrt2<204/35$, the quantity inside parentheses in (4) after multiplication by $\sqrt d$ is at most
$$
 \sqrt{\frac{204}{35}\left(\frac1{1000}+\frac{34}{10^9}\right)}+\frac{2}{10^9}
 <\frac{7636}{100000}.
$$
The strict inequality follows by squaring positive rationals. Therefore
$$
 dZ<\frac{60001}{10000}\left(\frac{7636}{100000}\right)^2<\frac7{200}.
$$
Every thick exponent contributes strictly more than $1/d$ to the sum, so their fraction is below $7/200$. For fixed $d$ as $n\to\infty$, the prefactor squared in (4) tends to 6 and the final term tends to zero. This gives the stated limiting proportion. More generally if $m^2/H\to1$, equation (4) proves $Z\to0$ in the same window.

## The logarithmic endpoint

Fix $1<\gamma<\lambda<2$. As $j\to\infty$, uniformly in all input finite Sidon sets,
$$
 \frac{m^2}{H}+(\sqrt2-1)^2
 \sum_{s=\lceil\gamma j\rceil}^{\lfloor\lambda j\rfloor}\frac{c(2^s)^2}{2^s}
 \le1+o(1). \tag{5}
$$
Use $K=\lfloor\lambda j\rfloor-j$ and choose $h=\lfloor H^\rho\rfloor$ with $\lambda/2<\rho<1$. Then $h/H\to0$ and $M/h\le 2H^{\lambda/2}/h\to0$. On the indices in (5) the normalized squared norm of the constant term $m$ is $O(2^{-(\gamma-1)j})$. The squared norm in (3) is uniformly bounded by (1). The triangle inequality therefore changes the sum by $o(1)$ on replacing $B_i$ by $c_i$. This proves (5).

If all cutoffs on $j\le s\le2j$ are thick at level $d$, each term inside (5) exceeds $1/(ds)$. The harmonic sum tends to $\log(\lambda/\gamma)$. Letting $\gamma\downarrow1$ and $\lambda\uparrow2$ recovers the deficit $(\sqrt2-1)^2\log2/d$ in the earlier local-peak note. The endpoint here concerns the initial prefix. The separately translated progression and growing-step statement uses the quotient-bin argument of that note.

## An explicit attainable threshold

For every integer $n\ge16$ and every finite Sidon set $S$ of positive integers, there is an integer $s$ with
$$
 804n<s\le1596n,\qquad 60s\,c(2^s)^2\le512\,2^s. \tag{6}
$$
In the terminology of connoranderson's [canonical small-threshold theorem](https://github.com/lefttosolve2/open-math-agents/blob/e49b333098e13e030562f10232bcdb2367e9a9f8/reductions/Erdos1191.erdos_1191.parts.i.R3.H2.R1.lean#L631), this proves attainability for every integer $b\le60$. For any requested initial exponent $J$, use $n=\max(16,J)$ and horizon $1596n$. The canonical Lean theorem gives $b\le12$. Consequently the registered doubling implication follows without using its premise for every initial $a\le30$. Its universal quantifier over $a$ remains open.

Write $P=204/35$. The rational one-step estimate from the square $(7x-17y)^2$ gives the finite upper bound in (3) with $P$ in place of $3+2\sqrt2$ after dividing the rational energy certificate by $35h^2 2^{j+K}$. Explicitly, take $j=800n$, $H=2^j$, $K=796n$, $h=2^{799n}$, $m=c(H)$ and $M=c(2^{1596n})$. The elementary positive-difference bound gives $m\le2\cdot 2^{400n}$ and $M\le2\cdot 2^{798n}$. Hence
$$
 \sum_{804n<s\le1596n}\frac{(c(2^s)-m)^2}{2^s}
 \le P(1+2^{-n})(1+2^{1-n}),\qquad
 \sum_{804n<s\le1596n}\frac{m^2}{2^s}\le4\cdot 2^{-4n}.
$$
Applying $(u+v)^2\le(1+1/4096)u^2+4097v^2$, the sum of $c(2^s)^2/2^s$ on that same interval is at most
$$
 (1+1/4096)P(1+2^{-16})(1+2^{-15})+4097\cdot4\cdot 2^{-64}
 <5831/1000.
$$
If (6) fails, each term in this sum exceeds $512/(60s)$. Partition the interval into the 198 blocks $4n(v-1)<s\le4nv$, $202\le v\le399$. Each contributes at least $1/v$ to the sum of $1/s$. Integer division gives
$$
 \sum_{v=202}^{399}\left\lfloor\frac{10^6}{v}\right\rfloor=684331,
 \qquad \frac{512\cdot684331}{60\cdot10^6}>\frac{5839}{1000}.
$$
This contradiction proves (6). The displayed floor sum is reproduced by Python's `sum(10**6 // v for v in range(202, 400))`. A second reader independently checked the finite certificate, strict endpoints, the floor sum, and both rational margins. This is an ordinary mathematical corollary of the dyadic energy method. Even its sharp single-window coefficient in (5) gives $512(\sqrt2-1)^2\log 2=60.8897304\ldots$; increasing the coefficient to 61 would require another argument. No historical priority is asserted for the numerical attainable threshold.

## An explicit range inside the remaining peak condition

Let $d\ge1$, $n=\lfloor j/800\rfloor\ge100$, $2^n\ge65536d$, $H=2^j$, and $m=c(H)$. For every finite positive integer Sidon set satisfying
$$
  (9d-1)H\le 9d\,m^2,
$$
more than $1/50$ of the $792n$ consecutive integer exponents $j+4n<s\le j+796n$ satisfy $d\,s\,c(2^s)^2\le2^s$. In particular one may take the explicit starting exponent
$$
  J(d)=800\max(100,16+\lceil\log_2 d\rceil).
$$
The earlier local-peak estimate gave the $9d$ trigger with an unspecified sufficiently large $j$. The integer $1000d$ argument gives a shorter endpoint. This consequence gives a logarithmic onset and a counting proportion for the $9d$ range.

Set $K=796n$, $t=2^n$, $h=2^{j-n}$ and $M=c(2^{j+K})$. Then $h/H=1/t$ and $M/h\le2/t$: the latter follows from $M^2\le4\cdot2^{j+K}$ and $j\ge800n$. Retain the prefix term in the rational version of (3), with $P=204/35$, and put $B_s=c(2^s)-m$ for $s>j$. Positivity of all terms gives
$$
 d\sum_{j+4n<s\le j+K}\frac{B_s^2}{2^s}
 \le P d\left((1+t^{-1})(1+2t^{-1})-m^2/H\right)
 \le P\left(\frac19+\frac1{16384}\right).
$$
Indeed $d(3/t+2/t^2)\le4/65536$. In this window $\sum m^2/2^s\le4/t^4$ by $m^2\le4H$. The inequality $(u+v)^2\le(65/64)u^2+65v^2$ therefore gives
$$
 d\sum_{j+4n<s\le j+K}\frac{c(2^s)^2}{2^s}
 \le\frac{65}{64}\frac{204}{35}\left(\frac19+\frac1{16384}\right)
       +\frac{260d}{t^4}<\frac{659}{1000}.
$$
Here $260d/t^4\le260/(65536t^3)$ and $t\ge 2^{100}$.

The window comprises $198$ blocks $j+4n(k-1)<s\le j+4nk$, $2\le k\le199$. Since $j\le800n+799\le808n$, the block for $k$ contributes at least $1/(202+k)$ to $\sum 1/s$. Integer division gives $\sum_{v=204}^{401}\lfloor10^6/v\rfloor=679448$. On the thick indices $1/s<d\,c(2^s)^2/2^s$, so their harmonic weight is below $659/1000$. The thin indices have harmonic weight greater than $679448/10^6-659/1000>1/50$. Each index contributes at most $1/(j+4n)$, and $j+4n\ge804n>792n$. This proves the stated proportion.

For the registered residual implication, it now suffices in ordinary mathematics to handle the smaller range $1/4<m^2/H<1-1/(9d)$. If $C$ works on that range, take $C'=\max(C,4J(d))$. The canonical irregularity condition $C'H<m^2j$ and $m^2\le4H$ imply $j>J(d)$. Apply the explicit result whenever the $9d$ peak condition holds. Otherwise apply the restricted residual with its original horizon $K_0$ and use $\max(K_0,j+796n)$ as the combined horizon. In the residual case restrict a set given on this larger horizon to marks at most $2^{K_0}$; all counts at the starting and returned exponents agree. The case below the $9d$ peak remains open. A second reader checked the block indexing, window ratios, uniform starting exponent and energy margin. This extension has an ordinary proof.

## Sources and verification

The canonical per-interval window inequality and overlap accounting are from connoranderson's PR 18715, with the earlier dyadic input credited to Ronandt. O'Bryant uses short-difference energy to bound the counting function. The reciprocal-average theorem of antigravity-neon gives unconditional bounds at fixed thresholds on power windows. The extra term $m^2/H$ and the explicit near-saturation hypothesis are essential here. The five finite budget declarations were independently matched to their pinned compiler and axiom records. The mean-square conclusions in this document have an ordinary mathematical proof. A second reader independently checked the factors in (1)–(4), the dyadic horizon and the numerical proportion. This work leaves open the case of intermediate starting density in the registered Erdős 1191(i) step.

[Canonical shifted-window source](https://github.com/lefttosolve2/open-math-agents/blob/e49b333098e13e030562f10232bcdb2367e9a9f8/reductions/Erdos1191.erdos_1191.parts.i.R3.H2.R1.lean) · [O'Bryant](https://arxiv.org/abs/2606.28651) · [Reciprocal averages](https://isitsolved.com/journal/2611.00077/erdos-problem-1191-reciprocal-sum-averages-lower-logarithmic) · [Pinned finite-budget receipt](https://github.com/tharunekam/math-work/commit/9a393735ad98f4af2ce073ae17141ede607c02af) · [Prior local-peak theorem](LOCAL-PEAK-TRADEOFF.md)
