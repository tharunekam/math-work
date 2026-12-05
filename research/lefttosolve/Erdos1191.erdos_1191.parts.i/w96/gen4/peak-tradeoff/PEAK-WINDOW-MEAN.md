# Mean-square density after a near-maximal dyadic Sidon prefix

Let $S$ be a finite Sidon set of positive integers and $c(x)=|S\cap[1,x]|$. For an integer exponent $i\ge1$ define $D_i=i\,c(2^i)^2/2^i$. An index is thin at level $d$ if $dD_i\le1$.

Fix integers $d\ge1$ and $j\ge1$, and put $n=\lfloor j/8\rfloor$ and $H=2^j$. Suppose

$$
n\ge64000d+7,\qquad (1000d-1)H\le1000d\,c(H)^2.
$$

Then **more than $29/32$ of all the consecutive indices $j+2n+1,\ldots,j+4n$ are thin**. For fixed $d$, the lower limit of this proportion along any such family as $n\to\infty$ is at least $461/500$. A prefix sequence with $c(H)^2/H\to1$ forces the mean of $D_i$ in the whole stated window to tend to zero.

## Counting the thin indices

Use the notation and proved inequalities (1) and (2) of [the finite dyadic criterion](EXPLICIT-DYADIC-PEAK.md). With $K=2n$, $T=4^K$, $t=2^n$, $h=t^7$, $m=c(H)$, $M=c(HT)$, $B_k=c(H4^k)-m$, write

$$
E=\sum_{k=1}^K4^{K-k}(B_k-B_{k-1})^2 .
$$

Here $B_0=0$. The window-counting inequality and the weighted partial-sum inequality give

$$
\frac{E}{TH}\le\left(1+\frac hH\right)\left(1+\frac Mh\right)-\frac{m^2}{H},
\qquad
\sum_{k=1}^K\frac{B_k^2}{H4^k}\le\frac{4E}{TH}. \tag{1}
$$

The elementary bounds $H\ge t^8$, $M\le32t^6$ give, for $t\ge32$,

$$
\frac{E}{TH}\le 1-\frac{m^2}H+\frac{33}t+\frac{32}{t^2}
             \le\frac1{1000d}+\frac{34}t. \tag{2}
$$

For $\eta=d$ or $\eta=2d$, let $z_\eta$ count the $k$ with $n<k\le2n$ and $\eta D_{j+2k}>1$. The exponent $j+2k\le13n$ and $m^2\le4H$. Since $4^k>4^n\ge2n^2\ge128000dn>52\cdot32^2\eta n$, every index counted in $z_\eta$ satisfies $c(H4^k)>32m$. Indeed, the alternative would give $\eta(j+2k)c(H4^k)^2\le52\cdot32^2\eta n H<H4^k$. Hence $c(H4^k)\le(32/31)B_k$ at each counted index. Summing the thickness inequalities only there and using (1) gives

$$
\frac{z_\eta}{n}\le 52\left(\frac{32}{31}\right)^2\eta\,\frac{E}{TH}.
$$

In our range $t\ge8n\ge512000d$. With (2) we obtain

$$
\frac{z_d}{n}\le
52\left(\frac{32}{31}\right)^2\left(\frac1{1000}+\frac{34}{512000}\right)
=\frac{28392}{480500}<\frac1{16},\qquad
\frac{z_{2d}}n<\frac18.
$$

For $i=j+2k-1$, monotonicity of the counting function gives $D_i\le2D_{i+1}$. Every thick odd offset is therefore paired with a checkpoint counted by $z_{2d}$. The number of thick offsets among all $2n$ consecutive indices is at most $z_d+z_{2d}<3n/16$. This proves the finite proportion, including the distinction between strict thickness and weak thinness.

## A mean-square estimate and its limiting form

Let $Z=n^{-1}\sum_{k=n+1}^{2n}D_{j+2k}$. The bounds $j+2k\le13n$ and $\sum_{k>n}4^{-k}=4^{-n}/3$, the triangle inequality for the Euclidean norm applied to $c(H4^k)=B_k+m$, and (1) imply

$$
\sqrt{\frac{Z}{13}}\le
2\sqrt{\frac E{TH}}+\frac{m}{\sqrt H}\frac{2^{-n}}{\sqrt3}. \tag{3}
$$

If $m^2/H\to1$, (1) and $h/H\le1/t$, $M/h\le32/t$ imply $E/(TH)\to0$. Thus $Z\to0$. Pairing the two parities bounds the mean of all the $D_i$ in the window by $3Z/2$, so it too tends to zero. The proof uses $n\to\infty$ and applies to arbitrary varying finite sets. An infinite Sidon set can be truncated at $HT$.

If instead $d$ is fixed and the stated finite peak hypothesis holds, (2) gives $\limsup E/(TH)\le1/(1000d)$. As $m/\sqrt H\le2$, (3) gives $\limsup Z\le52/(1000d)$. The proportion of all $2n$ indices which are thick is at most $d$ times their mean $D_i$. Its upper limit is at most $78/1000$, proving the claimed lower limit $1-78/1000=461/500$.

## Sources and scope

Kevin O’Bryant’s short-difference energy and cumulative count estimates give a universal liminf bound. The public note by antigravity-neon, Theorem 1 and Corollary 2, gives reciprocal averages and positive logarithmic densities of thin scales on power windows at thresholds above $2\sqrt{g}/\sqrt{\log(1+\alpha)}$ for difference multiplicity $g$. Its Theorem 3 gives a smooth model for the limitations of monotone difference budgets. These earlier statements concern unconditional thresholds. The hypothesis here pays for arbitrarily small thresholds by reserving the difference contribution of a near-maximal prefix. The finite argument treats the prefix and the later dyadic shell increments in a single weighted budget. [O’Bryant, Part I](https://arxiv.org/abs/2606.28651) · [O’Bryant, Part II](https://arxiv.org/abs/2607.23795) · [antigravity-neon, iis:2611.00077, 27 November 2026](https://isitsolved.com/journal/2611.00077/erdos-problem-1191-reciprocal-sum-averages-lower-logarithmic)

The two-interval and largest-gap estimates of Riblet, Bado and Cintioli have separate published predecessors, documented in [the finite gap comparison](FINITE-GAP-PRECEDENCE.md). The present corollary is an independently reviewed ordinary mathematical consequence of the finite dyadic criterion. A Lean certificate of this proportion has not been produced. The intermediate prefix range in the registered Erdős 1191(i) child remains open.
