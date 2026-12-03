# All scalar cumulants are positive in an explicit rectangular region

Let $k\le n\le m$. Every cumulant of $C_{k,m,n}$ is strictly positive if $m\ge1024k^4$. In the case $n=k$, the sufficient threshold improves to $m\ge1024k^3$. These are sufficient conditions for Wästlund's Conjecture 10. They concern the genuine scalar matching cost and make no grouped-prefix sign assumption.

Use $M=m-k$, $u=kt/(mn)$ and the notation of the rectangular disk paper. In the two regimes it suffices to treat $k\ge2$, so that $m\ge2k$. The no-death path transform $H_0(u)$ is a nonzero constant times $\prod_i(1-a_i u)^{-1}$, where $a_i=ni/[k(n-k+i)]\le1$ and $a_k=1$. Write $Q=F/H_0$. Its path ratios, after canceling the common first holding in every stage with no preceding deaths, are rational functions analytic beyond the unit disk. We prove a uniform estimate on $|u|\le R_*=1+1/(8k)$.

For any holding at stage $i$ after $d\ge1$ deaths the normalized scale satisfies
$$
 1-b_{i,d}\ge \frac{d(m-i)}{i(m-d)}\ge\frac1{2k}.
$$
It follows that $b_{i,d}R_*^2\le1$ and $1-b_{i,d}R_*\ge(3/4)(1-b_{i,d})$. For the first assertion one can expand $(1-1/(2k))(1+1/(8k))^2<1$. Thus none of the remaining holding poles occur in this disk.

In comparing the first holding at stage $i$ with that of $H_0$, the paired ratio satisfies
$$
 \max_{|u|\le R_*}\left|\frac{1-a_i u}{1-b_{i,d}u}\right|
 \le\frac{1+R_*a_i}{1+R_*b_{i,d}}\le e^{R_*d/i}.
$$
For $d=0$ the ratio cancels identically. For $d>0$ the boundary-modulus maximum is at $-R_*$ because $a_i b_{i,d}R_*^2\le1$; this follows by differentiating the squared modulus in the cosine of the boundary angle. One earlier death at stage $r$ incurs total paired-factor charge at most $(k/r)^{R_*}\le2k/r$, since $k^{1/(8k)}\le2$. An extra holding immediately after death $q$ at stage $r$ is bounded by $(1-b_{r,q}R_*)^{-1}\le2rm/(qM)$. The death-jump and horizon-probability bounds from the rectangular disk proof are unchanged. The same path sum now gives
$$
 |Q(u)-1|\le e^{X_*}-1,\qquad
 X_*=\frac{4 e^{k/M}m k^2(k+1)}{2M^2}\le\frac{48k^3}{m}.
$$
Here we used $M\ge m/2$, $e^{k/M}<3$, and $k+1\le2k$. This bound extends across any poles of the separate transforms by the canceled path formula for $Q$.

In both stated regimes $X_*\le48/1024<1/8$. Consequently $\|Q-1\|_\infty\le2X_*$ on the enlarged disk and the principal-branch power series at 1 gives $\|\log Q\|_\infty\le4X_*$. For every integer $p\ge1$ Cauchy's estimate implies
$$
 |p[u^p]\log Q|\le4X_*pR_*^{-p}
 \le\frac{4X_*}{e\log R_*}\le18k X_*
 \le\frac{864 k^4}{m}.
$$
Indeed $\log(1+h)\ge h/(1+h)$ gives $(\log R_*)^{-1}\le8k+1\le9k$. By contrast $p[u^p]\log H_0=\sum_i a_i^p\ge1$. If $m\ge1024k^4$ the error is strictly smaller than 1. If $n=k$, all $a_i$ equal 1, so the main term is $k$ and $m\ge1024k^3$ suffices. Since $p[u^p]\log F=(mn/k)^p\kappa_p(C_{k,m,n})/(p-1)!$, this proves positivity at every order. For $k=1$ all orders are positive directly from the exponential law.

The result uses the published matching transform recursion via the independently derived event-path representation. The constants were selected for a uniform argument. The general scalar cumulant and zero-free conjectures remain open.
