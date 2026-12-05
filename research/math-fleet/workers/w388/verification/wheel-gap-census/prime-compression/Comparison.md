# Comparing arbitrary prime covers with the genuine primorial cover

Write $Y(z)$ for the covering maximum in Erdős 687 and $h(k)$ for the Jacobsthal function in Erdős 970, uniform over integers having at most $k$ prime divisors. The asymptotic conclusions below are mathematical deductions. The Lean file targets the exact finite implication with both canonical definitions. Its strict job must return before that implication is described as kernel-accepted.

## Finite conversion

Let one class at each prime in a finite set $P$ cover the entire interval $[1,H]$. Keep the assigned classes at primes through $u$, filling any absent small rows arbitrarily. Each remaining point can be charged to one large assigned prime $q>u$. At any one prime the points have a common residue modulo $q$. The map sending a charged point $n$ to $(q,\lfloor(n-1)/q\rfloor)$ is injective. Its second coordinate lies between zero and $\lfloor(H-1)/(u+1)\rfloor$. Consequently at most

$$
 |P\cap(u,\infty)|\big(1+\lfloor(H-1)/(u+1)\rfloor\big)
$$

points remain. Give each such point a distinct prime in $(u,z]$, assigning that point's residue to the new prime. Every original point is now covered at cutoff $z$. The reserve includes every prime in that band because all original rows above $u$ were discarded before patching.

For an integer $m>0$, a block $t,t+1,\ldots,t+H-1$ containing no integer coprime to $m$ yields an instance on $[1,H]$. Use $P=\{q:q\mid m,\ q\text{ prime}\}$ and the class $1-t\pmod q$. This also handles negative starting integers $t$. For $u\le z$ and $D=\pi(z)-\pi(u)$, we obtain the pointwise implication

$$
  k\big(1+\lfloor Y(z)/(u+1)\rfloor\big)\le D
   \quad\Longrightarrow\quad h(k)\le Y(z)+1. \tag{1}
$$

Indeed taking $H=Y(z)+1$ in the previous transfer rules out a coprime-free block of that length for every modulus with at most $k$ distinct prime divisors. The conventional offset is essential. At $H=0$ the positive-index set is empty, so the transfer still holds using natural subtraction.

## Ordinary orders on logarithmic scales

A direct version converts an arbitrary complete $k$-row cover of length $H\ge1$ to one at the integer cutoff

$$
 z\ll \sqrt{kH\log(2kH)}+k\log(2kH).
 \tag{2}
$$

Take twice an integer $u$ at least a sufficiently large absolute constant times the right hand side. The prime number theorem gives $\pi(2u)-\pi(u)\gg u/\log(2u)$, which exceeds $k(H/(u+1)+1)$. A finite adjustment covers small $k,H$. Here $k\ge1$, and $\log(2u)\ll\log(2kH)$. Both terms of the bound serve a purpose: even a very large prime may remove one site.

Use subscripts plus or minus for the limsup or liminf, respectively, of $\log Y(x)/\log x$ and $\log h(k)/\log k$, denoted by $A_\pm,B_\pm$. We obtain

$$
 1\le \frac{2B_\pm}{1+B_\pm}\le A_\pm\le B_\pm\le2.
 \tag{3}
$$

The standard primorial specialization $Y(x)+1\le h(\pi(x))$ and $p_k\sim k\log k$ give $A_\pm\le B_\pm$. Between successive primes $Y$ stays constant and $\log p_{k+1}/\log p_k\to1$. The known general quadratic bound gives $B_\pm\le2$. Distinct fresh primes cover the first $\pi(x)$ sites, so $A_\pm\ge1$.

For the upper-limit reverse inequality, choose a sequence realizing $B_+$ and take $H=h(k)-1$, which is attained by minimality of $h(k)$ whenever $H>0$. Formula (2) gives $\log z/\log k\le (1+B_+)/2+o(1)$. Since $Y(z)\ge H$, this gives $A_+\ge2B_+/(1+B_+)$.

For the lower-limit reverse inequality, take a sequence $z\to\infty$ realizing $A_-$, set $u=\lfloor z/2\rfloor$ and take $k=\lfloor D/(1+\lfloor Y(z)/(u+1)\rfloor)\rfloor$. If $A_-<2$, then $\log k/\log z\to 2-A_->0$, including $A_-=1$, where the denominator is $z^{o(1)}$. Formula (1) gives $B_-\le A_-/(2-A_-)$. If $A_-=2$, the asserted inequality follows immediately from the general bound $B_-\le2$. Neither interchange of limsup with liminf nor comparability of the actual finite primorial and unrestricted extrema is needed.

In particular, the statement $Y(x)\ll_\varepsilon x^{1+\varepsilon}$ for all fixed $\varepsilon>0$ is equivalent to $h(k)\ll_\varepsilon k^{1+\varepsilon}$ for all fixed $\varepsilon>0$. The analogous existence of arbitrarily large almost-linear subsequences is equivalent as well. These are comparisons of two open estimates. The unqualified order of $Y$ required in Erdős 687(i) remains open.

## A pointwise refinement using admissible tuple packing

Let $U_u(L)$ be the largest number of integers in an $L$-term consecutive interval omitting one residue modulo every prime through $u$, maximized over all assignments. One can replace the factor $L=1+\lfloor(H-1)/(u+1)\rfloor$ in the finite conversion by $U_u(L)$. On any discarded class modulo $q>u$, the surviving positions have the form $c+qj$ for $j$ in an interval of length at most $L$. As $q$ is a unit modulo each old prime, the surviving indices $j$ omit one residue there. Relabelling the consecutive index interval transfers the definition. This is a written refinement; the Lean source proves the elementary quotient count.

If $L\le u$, a surviving set is an admissible tuple for all primes, since every larger prime has more classes than sites. The standard large sieve or the classical admissible diameter bound gives $U_u(L)\ll L/\log(2L)$ in this range, with an absolute constant. This refines (1), particularly when $H/z$ is large. For example, suppose $Y(z)\ll z(\log z)^b$ uniformly for some fixed $b>0$. For large $k$ choose $z=C_b k(\log k)^{b+1}/\log\log k$, $u=\lfloor z/2\rfloor$. The integer $L=1+\lfloor Y(z)/(u+1)\rfloor\ll (\log z)^b$ is at most $u$. Monotonicity of $t/\log(2t)$ for $t\ge2$ and the bounded small-$t$ cases give $U_u(L)\ll_b (\log z)^b/\log\log z$. Our reserve has $\gg z/\log z$ primes and suffices when $C_b$ is large. Thus $h(k)\ll_b k(\log k)^{2b+1}/\log\log k$, with dependence also on the hypothesized bound. No specific value of $b$ has been established by this argument.

## Provenance and scope

Ford, Green, Konyagin, Maynard and Tao define the primorial covered-interval quantity and its connection to the primorial Jacobsthal function in Section 1.1 of *Long gaps between primes*, [doi:10.1090/jams/876](https://doi.org/10.1090/jams/876). Iwaniec treated arbitrary prime sets in *On the problem of Jacobsthal*, 1978. Vaughan's proposed near-linear general upper bound and the contemporary quadratic bound are discussed in [OpenAI, *A quadratic bound for Jacobsthal's function*](https://github.com/openai/math/tree/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/A-quadratic-bound-for-Jacobsthals-function-September-25-2026). Hajdu and Saradha's Theorem 1.2, [doi:10.1090/S0025-5718-2012-02581-6](https://doi.org/10.1090/S0025-5718-2012-02581-6), shows that equal cardinality need not give identical maxima. Costello and Watts, [Theorem 2.1](https://doi.org/10.1090/S0025-5718-2014-02896-2), explain the arithmetic-progression to consecutive-interval transport behind the refinement.

François Brunel's [pinned manuscript](https://github.com/francoisbrunel/open-math-agents/blob/12a9f5d8f7fd3a39b7e3fafe4c5c168491243bb2/research/erdos687/couverture_par_echelles_687.tex#L1107) uses the survivor stock of an early cutoff and per-large-prime charges for arbitrary prime moduli. Rahil Banthia's [Palomar release](https://delphi.science/r/palomar/PALOMAR-2026-12-04-000091) treats both uniform upper estimates. Single-site patching is also standard in covering problems. The statements above are explicit deductions from these elementary ideas. No priority is claimed. This work stays within W388 as a comparison for $Y$, with neither a new claim on Erdős 970 or 687(iii), nor a direct submission for either.
