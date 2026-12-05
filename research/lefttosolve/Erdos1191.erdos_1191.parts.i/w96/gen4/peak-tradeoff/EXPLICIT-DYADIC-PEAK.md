# An explicit finite thin-scale criterion near a maximal Sidon prefix

Let $S$ be a finite Sidon set of positive integers. Write $c(x)=|S\cap[1,x]|$. Fix integers $d\ge1$ and $j\ge1$, put $H=2^j$ and $n=\lfloor j/8\rfloor$. Assume $n\ge64000d+7$. If

$$
 (1000d-1)H\le1000d\,c(H)^2,
$$

then some $j\le i\le j+4n$ satisfies $d\,c(2^i)^2 i\le 2^i$. The proof only uses integer inequalities. The companion local-peak note gives the stronger threshold $(9d-1)/(9d)$ by an asymptotic argument. This explicit version gives the uniform starting exponent and ends by exponent $3j/2$.

## A finite inequality for quadrupling shells

Let $m=c(H)$, $K=2n$ and $h=2^{7n}$. Define $B_0=0$, $B_k=c(H4^k)-m$ and $\Delta_k=B_k-B_{k-1}$ for $k\ge1$. Put $M=c(H4^K)$ and $T=4^K$. Then

$$
 h^2\left(Tm^2+\sum_{k=1}^K4^{K-k}\Delta_k^2\right)
 \le T(H+h)(hM+h^2). \tag{1}
$$

To see this, take the marked prefix and the disjoint marked shells $(H4^{k-1},H4^k]$. A block with $b$ marks in $w$ consecutive positions satisfies $(hb)^2\le(w+h-1)(hb+2R)$, where $R=\sum_{e<h}(h-e)$ over its positive differences. This follows by summing the populations of all length-$h$ windows meeting the block and applying Cauchy–Schwarz. The positive gap sets of distinct blocks are disjoint, so $\sum R\le h(h-1)/2$. Multiply the prefix inequality by $T$ and the $k$th shell inequality by $4^{K-k}$. The product of each coefficient with its $w+h-1$ is at most $T(H+h)$. Summing gives (1).

For a sequence $f_k$ put $A_f(0)=0$ and $A_f(k+1)=4A_f(k)+f_{k+1}^2$, so $A_f(K)=\sum_{k=1}^K4^{K-k}f_k^2$. The inequality

$$
 A_B(k)+B_k^2\le4A_\Delta(k) \tag{2}
$$

follows by induction. Use $2(B_k+\Delta_{k+1})^2\le4B_k^2+4\Delta_{k+1}^2$ in the induction step.

## Cost of avoiding every thin checkpoint

Assume no exponent in the stated window is thin. At every $n<k\le2n$ we have $d\,c(H4^k)^2(j+2k)>H4^k$ and $j+2k\le13n$. The basic Sidon estimate gives $m^2\le4H$. Indeed, $m(m-1)\le2H$ by distinct positive differences, and for $m\ge2$ we have $m\le2(m-1)$. Also $4^k>4^n\ge208dn$, since $2^n\ge n$ and $n\ge64000d+7$. If $c(H4^k)<2m$, its square would be at most $16H$, contradicting the checkpoint inequality. Thus $c(H4^k)\le2B_k$ and

$$
 H4^k\le 52dn B_k^2.
$$

Multiply by $4^{K-k}$ and sum the $n$ checkpoints. Combining with (2) gives $TH\le208d A_\Delta(K)$.

For completeness the endpoint estimates needed below are $1000d h\le H$ and $1000d M\le h$. Write $t=2^n\ge64000d+7$. Then $t^8\le H\le128t^8$, $4^K=t^4$ and $h=t^7$. The same Sidon estimate gives $M^2\le4H4^K\le512t^{12}$, hence $M\le32t^6$. The required two estimates follow immediately.

Let $a=1000d$ and $E=A_\Delta(K)$. The peak condition gives $aH\le am^2+H$. The tail bound gives $4TH<aE$ since $E>0$ and $4\cdot208<1000$. Consequently $(a+3)TH<a(Tm^2+E)$. By (1),

$$
 a^2h(Tm^2+E)
 \le T a^2 (H+h)(h+M)
 \le T(a+1)^2 Hh
 \le Ta(a+3)Hh.
$$

Here $ah\le H$, $aM\le h$, and $(a+1)^2\le a(a+3)$ for $a\ge1$. Cancel $ah>0$ to contradict the preceding strict inequality.

This solves the stated high-occupancy subcase. The registered child also requires handling $1/4<m^2/H<1-1/(1000d)$ and the additional trigger $CH<m^2j$. The research implementations are being tested separately against the canonical parent and Mathlib pins.
