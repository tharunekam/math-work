# Prime offsets for partially aligned primorial intervals

Let \(P_z=\prod_{p\le z}p\), let \(x\ge2\), and let \(c\) be an integer. A survivor is an integer coprime to \(P_x\) in \([c+1,c+H]\). Write \(E(c)=\{p\le x:p\nmid c\}\), where \(p\) always denotes a prime. For a fixed \(\varepsilon>0\) set \(u=1+\varepsilon\) and \(H=\lfloor x^u\rfloor\).

## A uniform sufficient condition

Suppose \(0<a\le1\) is fixed and \(P_{x^a}\mid c\). Uniformly in \(c\), the number of surviving sites \(c+q\) with \(x<q\le H\) prime is at least
\[
\left(1-2\log\frac{u-a}{a(u-1)}+o(1)\right)\frac{H}{\log H}.
\]
In particular, a positive fraction of the candidate primes survive when
\[
a>\frac{1+\varepsilon}{1+\varepsilon\sqrt e}.
\]
This supplies a survivor in each of at least \(P_x/P_{x^a}\) distinct intervals, indexed by their left endpoints modulo \(P_x\). For each fixed admissible \(a<1\), the number of these endpoints has logarithm \(\vartheta(x)-\vartheta(x^a)=(1+o(1))x\). Their fraction of the full period is precisely \(1/P_{x^a}\).

**Proof.** For any \(p\mid P_x\) dividing \(c\), the prime \(q>x\) has \(c+q\not\equiv0\bmod p\). Each \(p\in E(c)\) can remove only primes in the reduced class \(-c\bmod p\). Thus, whenever \(H>x\), a finite lower bound is
\[
\pi(H)-\pi(x)-\sum_{p\in E(c)}\frac{2H}{(p-1)\log(H/p)}. \tag{1}
\]
The Brun–Titchmarsh inequality of Montgomery and Vaughan gives each summand. Apply the interval form to \((1/2,H+1/2]\) of length \(H\), which contains exactly the same primes as \([1,H]\) for integral \(H\). After normalization by \(H/\log H\), the amount subtracted is at most \(\sum_{p\in E(c)}2\log H/((p-1)\log(H/p))\). Normalization by the number of candidate primes instead introduces a multiplicative \(1+o(1)\) by the prime number theorem.

Here \(E(c)\subset(x^a,x]\). Replacing \(1/(p-1)\) by \(1/p\) introduces \(o(1)\) in the normalized sum, since the logarithm ratio is uniformly bounded. Replacing \(\log H\) by \(u\log x\) likewise introduces \(o(1)\). Mertens' prime reciprocal estimate and partial summation give, for continuously differentiable \(f\) on \([a,1]\),
\[
\sum_{x^a<p\le x}\frac{f(\log p/\log x)}p
=\int_a^1 f(t)\frac{dt}{t}+o(1).
\]
Uniformity over moving endpoints in partial summation follows from \(x^a\to\infty\). With \(f(t)=2u/(u-t)\) the integral equals \(2\log((u-a)/(a(u-1)))\). Finally \(\pi(H)-\pi(x)=(1+o(1))H/\log H\). Solving for an integral strictly below one gives the displayed threshold. Multiples of \(P_{x^a}\) give the endpoint count. Equality at the stated threshold gives no positive bound by this argument.

## Absorbing exceptional small primes into an offset

Let \(g\ge1\) have every prime factor in \(E(c)\) and put \(L=\lfloor H/g\rfloor>x\). The number of surviving sites \(c+gq\), for prime \(x<q\le L\), is at least
\[
\pi(L)-\pi(x)-\sum_{\substack{p\in E(c)\\p\nmid g}}
  \frac{2L}{(p-1)\log(L/p)}. \tag{2}
\]
A prime \(p\mid g\) cannot hit any site because \(p\nmid c\). Every prime \(p\le x\) dividing \(c\) is coprime to \(gq\). The remaining primes each remove one reduced class of \(q\) modulo \(p\), namely \(-c g^{-1}\). This proves (2).

For a sequence \(c=c(x)\), let \(g\) be the product of all \(p\in E(c)\) with \(p\le x^a\). If \(\log g=o(\log x)\), then \(\log L/\log x\to u\). Applying the same calculation, uniformly on \([a,1]\) since \(u>1\), gives at least \((1-2\log((u-a)/(a(u-1)))+o(1))L/\log L\) surviving offsets. This permits any fixed finite collection of exceptional small primes, including \(2\) when \(c\) is odd. More generally, if \(\log g/\log x\to\gamma<u-1\), replace \(u\) throughout the coefficient and the threshold by \(u-\gamma\). At fixed absorbed exceptional support, the squarefree product is the smallest scale absorbing it.

For example, with \(x=100,\ H=1000,\ E(c)=\{2,83,89,97\}\), every ordinary prime offset is excluded by parity. For \(g=2\), there are 70 candidate primes, and integer Brun–Titchmarsh caps of 6 at each remaining prime guarantee at least 52 surviving sites for every compatible centre. Direct row enumeration improves this bound to 64.

## Pooling candidate sites

Take a finite set of distinct positive scales \(g\) with prime factors in \(E(c)\), and let \(A\) be the union of the sets of offsets \(gq\) just defined. These sets are pairwise disjoint because \(q>x\) is the unique prime factor exceeding \(x\) in \(gq\). For each \(p\in E(c)\), define
\[
M_p(A)=\max_{1\le r<p}\#\{t\in A:t\equiv r\bmod p\}.
\]
The centre chooses one reduced forbidden class for the entire set \(A\) at each \(p\). Hence at least \(|A|-\sum_{p\in E(c)}M_p(A)\) sites survive. Subadditivity of each maximum makes this at least the sum of the individual lower bounds, before truncation at zero. One can always omit a scale to test a smaller union.

For \(x=7,\ H=39,\ E(c)=\{3,5,7\}\), scale 1 gives eight offsets and scale 3 gives two. The individual bounds both equal zero. The pooled maxima are respectively 4, 3, and 2, so one site is certified. Exhaustive enumeration over the 48 compatible centres modulo 210 gives an actual minimum of two, first attained at \(c=122\).

In the aligned case there is a limit to enlarging the candidate set by using other positive offsets. If \(2a\ge u\), any integer \(1\le t\le H\) coprime to \(P_{x^a}\) is 1 or a prime exceeding \(x^a\), since two prime factors exceeding \(x^a\) already have product greater than \(H\). Thus all possible surviving offsets beyond the primes in \((x,H]\) number at most \(1+\pi(x)=o(H/\log H)\). For \(0<\varepsilon\le1/\sqrt e\), every \(a\) strictly above the sufficient threshold satisfies this restriction. The argument concerns candidate supply. Sharper bounds on residue-class counts or their intersections could strengthen the sufficient condition.

The estimates apply to the stated classes of centres in the Jacobsthal formulation of Erdős 687(iii). Bounding the longest gap requires control for every centre.

**Sources and replay.** H. L. Montgomery and R. C. Vaughan, “The large sieve,” *Mathematika* **20** (1973), 119–134, Theorem 2, inequality (1.10). [Authors' paper](https://personal.science.psu.edu/rcv4/personal/Publications/large_sieve.pdf). Running [verify_prime_offsets.py](verify_prime_offsets.py) with Python 3 regenerates [finite.json](finite.json) on standard output. The finite Brun–Titchmarsh calculation uses a rational lower bound on the logarithm from the positive series for \(2\operatorname{atanh}((L-p)/(L+p))\).
