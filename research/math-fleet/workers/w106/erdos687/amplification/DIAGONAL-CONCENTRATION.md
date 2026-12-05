# The original gap bound and the frequency of empty linear windows

Write $P_X=\prod_{p\le X}p$, $Y(x)$ for the maximum length of a fully covered interval at sieve cutoff $x$, and $D(X)$ for the fraction of residues $b\bmod P_X$ for which $b+1,\dots,b+X$ are all divisible by primes at most $X$. The following are equivalent.

1. For every $\epsilon>0$, eventually $Y(x)\le x^{1+\epsilon}$. Allowing a multiplicative constant depending on $\epsilon$ gives the same assertion after shrinking $\epsilon$.
2. For each fixed $0<\eta<1$, eventually $D(X)\le\exp[-X^{1-\eta}]$.

All cutoffs and lengths tend to infinity through integers. There is no assertion uniform in $\eta$ about the threshold for $X$. The window in $D(X)$ has exactly $X$ sites.

## A finite tail bound using independent row counts

Freeze arbitrary early residues through $z<X$ in a length-$N$ interval, $1\le N\le X$. Let $S$ be its $m$ residual sites. Give each prime $z<p\le X$ an independently uniform forbidden residue. For each such prime let $H_p$ count the sites of $S$ in that residue. Set $L$ to any positive integer at least $\max_{z<p\le X}\lceil N/p\rceil$ and put $R=\sum_{z<p\le X}1/p$. For every real $s>0$,
$$
 \mathbb P(\text{tail covers }S)\ \le\
 \exp\left\{-\left[s-(e^s-1)R\right]m/L\right\}.
$$
Indeed $0\le H_p\le L$, $\mathbb E H_p=m/p$, and the $H_p$ are independent because $S$ is fixed. Convexity of $u\mapsto e^{su}$ gives $e^{sH_p/L}\le1+(e^s-1)H_p/L$. Complete coverage entails $\sum H_p\ge m$, since repeated hits only increase the sum. Markov's inequality and independence then bound its probability by
$$
 e^{-sm/L}\prod_p\mathbb E[e^{sH_p/L}]
 \le e^{-sm/L}\prod_p(1+(e^s-1)m/(pL))
 \le \exp[-(s-(e^s-1)R)m/L].
$$
The row caps need not be attained, and sites may repeat residues at every late prime. With $s=\log 2$ the exponent coefficient is $\log 2-R$. When $0<R<1$, choosing $s=\log(1/R)$ gives the larger coefficient $-\log R-1+R$. If there are no late primes, complete coverage requires $m=0$.

## An integer proof using assignment weights

The argument also has a proof using only natural-number sums and powers, plus a single elementary induction. For $L\ge1$ and $0\le h\le L$,
$$
 (1+1/(2L))^h\le 1+h/L.
$$
At $h=0$ both sides equal one. At the inductive step the product of $1+h/L$ by $1+1/(2L)$ is at most $1+(h+1)/L$ because $h\le L$. Let $F$ be the late primes, $k=|F|$ and $C$ the number of covering residue assignments. Give an assignment $a$ the integer weight $w(a)=\prod_{p\in F}(L+H_p(a_p))$. The sum of the weights over **all** assignments equals $\prod_{p\in F}(pL+m)$ by distributivity, since $\sum_{r\bmod p}H_p(r)=m$. On every cover the preceding induction gives $w(a)\ge L^k(1+1/(2L))^m$. Summing only over the covers and clearing denominators proves
$$
 \boxed{C(2L+1)^mL^k\le(2L)^m\prod_{p\in F}(pL+m).}
$$
Since $L\log(1+1/(2L))\ge L/(2L+1)\ge1/3$, the conditional probability is at most $\exp[-(1/3-R)m/L]$. The elementary Chebyshev estimate in the proof below has $\limsup R<1/3$, which is sufficient for the same equivalence. The sharper choice $s=\log2$ above also gives an integer estimate by raising to the $L$-th power before exponentiating the product: $2^mL^{kL}C^L\le(\prod_{p\in F}(pL+m))^L$.

## The bounded-differences alternative

Let $W$ be the number of residual sites after all the tail rows. The conditional mean equals $\mu=m\prod_{z<p\le X}(1-1/p)$. Altering the residue of $p$ changes $W$ by at most $c_p=\lceil N/p\rceil$. Indeed, with every other row fixed, $W$ is the size left by them minus the number in one chosen class of $p$. The differences of those row counts are bounded by the largest one; no factor two enters. Conditioning successively on the residue coordinates gives a Doob martingale whose conditional increment at $p$ has support in an interval of width at most $c_p$: for any two choices of that residue the conditional expectations over the remaining choices differ by at most $c_p$. Hoeffding's lemma applied conditional on the preceding coordinates bounds its negative exponential moment by $\exp(s^2c_p^2/8)$. Multiplying the conditional bounds, using Markov on zero survivors, and choosing $s=4\mu/\sum_p c_p^2$ gives
$$
 \mathbb P(W=0)\le\exp(-2\mu^2/\sum_p c_p^2)
$$
when the sum in the denominator is positive. In the linear-window case $N=X$ one has $\sum c_p^2\le 4 X^2\sum_{n>z}n^{-2}\le4X^2/z$. These finite identities and estimates require no hypothesis about prime gaps.

Pinned Mathlib includes Hoeffding's lemma, Hoeffding bounds for independent sums, and an Azuma–Hoeffding theorem for conditionally sub-Gaussian increments in the module Probability.Moments.SubGaussian. The step identifying the above sieve exposure with a bounded-differences martingale is additional work. The preceding proof by independent hit counts avoids that martingale entirely. No checked Lean proof of the diagonal equivalence is claimed by this note.

## From a gap bound to a small diagonal probability

Fix $0<\eta<1$. Choose $\delta=\min(\eta/4,1/64)$, $\rho=\delta/2$, $z=\lfloor X^{1-\delta}\rfloor$ and $t=\lfloor X^{1-\rho}\rfloor$. The gap bound at cutoff $t$ gives $Y(t)<X$ eventually: use any fixed $\epsilon$ with $(1-\rho)(1+\epsilon)<1$. For every frozen profile through $z$, its $m$ residual sites in the length-$X$ interval satisfy
$$
 m>\pi(t)-\pi(z).
$$
Otherwise assign each residual site to a different prime between $z$ and $t$, cover it with that prime's chosen residue, and fill unused rows arbitrarily. CRT would give a completely covered length-$X$ interval at cutoff $t$. Eventually $z<t/4$, so the classical Chebyshev lower bound for the number of primes in $(t/4,t]$ gives $m\gg t/\log t\gg X^{1-\rho}/\log X$, independently of the profile. This quarter-interval estimate is already formalized inside the accepted W106 Fourier-expansion child.

Mertens' theorem gives $R\to-\log(1-\delta)<\log2$. Alternatively use only an eventual Chebyshev upper bound $\pi(v)\le3v/\log v$. Partition $(z,X]$ into consecutive ratio-two bands, allowing a truncated end band. Each contributes at most $6/\log z$, and there are at most $\log(X/z)/\log2+1$ bands. Thus $\limsup R\le 6\delta/[(1-\delta)\log2]<\log2$ for the chosen $\delta$. Taking $L=\lceil X/z\rceil\ll X^\delta$, the independent hit-count bound gives, uniformly in the frozen profile,
$$
 \mathbb P(W=0\mid\text{early residues})
 \le \exp[-c_\delta X^{1-\rho-\delta}/\log X].
$$
Since $\rho+\delta<\eta$, this is at most $\exp[-X^{1-\eta}]$ eventually. Averaging over early residues and using CRT identifies this probability with $D(X)$. For the bounded-differences proof, $\prod(1-1/p)\ge1-R$ by the union bound, so $\mu\gg m$ without a prime-product asymptotic; it gives exponent $\gg X^{1-2\rho-\delta}/(\log X)^2$, also sufficient.

## The converse

If some fixed $\epsilon>0$ violates the eventual gap bound, there are arbitrarily large $x$ with a covered window of length $X=\lfloor x^{1+\epsilon}\rfloor$. Keep its rows through $x$ fixed. Every extension to primes through $X$ remains a cover. CRT therefore gives $D(X)\ge1/P_x$. Chebyshev's $\log P_x\ll x$ yields $D(X)\ge e^{-Cx}$. Select $0<\eta<\epsilon/(1+\epsilon)$. Then $X^{1-\eta}/x\to\infty$ along the violations, contradicting $D(X)\le e^{-X^{1-\eta}}$. The equivalence concerns the open original problem, so neither formulation in its full generality is proved here.
