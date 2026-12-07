# Finite derivatives and alternative prime products

Write $r(m)=\varphi(m)/m$, let $F$ be the limiting distribution, and use natural logarithms. The following construction describes a failure mode for attempts to find a positive derivative by choosing the primes in one infinite product. It concerns interior irrational points. It gives neither a solution nor a counterexample to Erdős 50.

## Statement

For any fixed $c>0$ there are uncountably many numbers $x=\prod_i(1-1/p_i)\in(0,1)$, with the $p_i$ in increasing order, having both properties below.

1. Every sufficiently long partial product with denominator $m=\prod_{i\le j}p_i$ satisfies $m\log m\,(r(m)-x)\gg\log m$.
2. Two sequences of other squarefree integers $Q\to\infty$ satisfy $Q\log Q\,(x-r(Q))\to c$ and $Q\log Q\,(x-r(Q))\to-c$, respectively.

On each side of each such $x$, either the upper Dini derivative is infinite or the upper and lower Dini derivatives differ by at least $e^{-\gamma}/(cx)$. In particular neither one-sided derivative is finite. The first property explains why checking only the denominators occurring in the chosen representation can miss the obstruction. The second property specifies the two selected sequences. It makes no claim about the best approximation among all squarefree denominators.

## Two-prime extension

Start with a sufficiently large prime as the initial denominator $q$. At a subsequent stage, $q$ is the product of the primes chosen so far. Choose primes $p'<p$ in one of $[1.1q,1.2q]$ and $[1.8q,1.9q]$ with $g=p-p'\ll\log q$. Either interval contains a positive constant times $q/\log q$ primes by the prime number theorem, so the mean gap gives such a pair. In particular $p'>q$, $g\ge2$, and neither prime divides $q$.

Set $Q=q p'$, $R=r(qp)$, $T=(p-1)p'/g$. Direct multiplication gives $r(Q)=R(1-1/T)$. Thus for every new prime $s>p$,

$$
r(qps)-r(Q)=R(1/T-1/s).
$$

Let $\sigma=+1,-1,+1,-1,\ldots$ on successive blocks. Define
$$
 s_0=\left(1/T-\sigma c/(R Q\log Q)\right)^{-1}.
$$

Here $Q\asymp q^2$, $T\asymp q^2/g$, and $s_0\sim T$ as soon as $R$ stays bounded away from zero. Choose $s=s_0+O(s_0/(\log s_0)^3)$ prime. The classical prime number theorem with its zero-free-region error implies that every sufficiently large interval ([u,u+u/(\log u)^3]) contains a prime. Now append (p,s) to the chosen list and repeat from (qps). The bounds used here hold inductively for every path. Starting with a large prime makes (R>1/2) throughout, since (p>q), (s\gg q^2/\log q), the block denominators grow at least quadratically, and the sum of all reciprocal primes appended after the seed is (O(1/q_{\rm seed})). The threshold may depend on (c). [An explicit prime number theorem remainder appears in Tenenbaum–Toulmonde, equation (1.4).](https://tenenb.perso.math.cnrs.fr/PPP/EulerLocal.pdf#page=3)

Replacing $s_0$ by $s$ changes $R(1/T-1/s)$ by $O(1/(T(\log q)^3))$. Multiplication by $Q\log Q$ makes the error $O(g/(\log q)^2)=o(1)$. After $qps$ the remaining factors change the product by $O(1/(qps))$, since the next selected prime exceeds $qps$ and subsequent denominators grow at least quadratically. Its contribution after multiplication by $Q\log Q$ is $O(\log q/s)=o(1)$. This proves

$$
Q\log Q\,(x-r(Q))=\sigma c+o(1).
$$

For a true prefix $m$, the next chosen prime $P$ is at most $C m$. Indeed $p\le2q$ at the first step of each block, and $s\ll q^2\ll qp$ at the second. Since $r(m)-x\ge r(m)/P\gg1/m$, every such prefix satisfies property 1. On the other hand, property 2 implies $x$ is irrational. If $x=a/b$, then $bQ(x-r(Q))$ would be an integer converging to zero while remaining nonzero.

To check uncountability, at each block retain one prime pair from each of the two disjoint intervals and one admissible $s$ per choice. If two infinite paths first differ at a common denominator $q$, their values immediately after appending $p$ differ by $\gg 1/q$, because the two possible prime ranges are separated by $0.6q$. The total remaining change along either path is $O((\log q)/q^2)$, starting with the corresponding prime $s$. Distinct binary paths therefore give distinct real numbers when the seed is large.

## The one-sided slope bound

The standard independent-prime model for the limiting law gives a cylinder at squarefree $Q$ by imposing its selected prime divisors and excluding the other primes through $Y=Q(\log Q)^3$. This event has probability $M(Y)/\varphi(Q)$ where $M(Y)=\prod_{p\le Y}(1-1/p)\sim e^{-\gamma}/\log Y$. Conditional on the cylinder, the expected ratio loss caused by larger primes is at most $\sum_{p>Y}p^{-2}\ll1/Y$. For $\delta=1/(Q(\log Q)^2)$, Markov's inequality puts a proportion $1-O(1/\log Q)$ of that mass in ([r(Q)-\delta,r(Q)]). The distribution is continuous, so either endpoint convention gives the same mass. The independent model follows from finite divisibility densities and the summable expected contribution of the omitted primes. [Tenenbaum–Toulmonde give continuity and the corresponding Euler transform, equations (1.1) and (1.11).](https://tenenb.perso.math.cnrs.fr/PPP/EulerLocal.pdf)

Put $d=|x-r(Q)|\sim c/(Q\log Q)$. Then $\delta=o(d)$, and the mass of the displayed interval divided by $d$ has lower limit at least $e^{-\gamma}/(cx)$. The interval is entirely on the side containing $r(Q)$. Its mass is the difference of two cumulative one-sided increments based at $x$, at radii $d$ and $d\pm\delta$. If the upper one-sided slope is finite, replacing either denominator by $d$ changes the quotient by $o(1)$. The larger and smaller quotients must then differ in the limit by at least the stated constant. Applying this along the two signs proves the assertion.

## Relation to the earlier work

The independent-prime cylinder estimate is standard. The public problem brief credits Steven Kulesza with a finite-derivative obstruction when $(\log m)|mx-\varphi(m)|\to0$, and credits earlier work on divergent upper derivatives for rapidly growing prime products. The parallel research note extends the necessary condition to divergence of this normalized defect at every finite two-sided derivative. The argument above applies that moving-interval idea quantitatively on opposite sides, using deliberately substituted primes that are absent from the chosen expansion. The dated brief also records the established Toulmonde asymptotic at each fixed attained ratio. The construction neither reproves that fixed-point asymptotic nor uses the four pending helper proofs. [Public problem brief](https://lefttosolve.com/p/Erdos50.erdos_50) · [Toulmonde, 2006](https://doi.org/10.1016/j.jnt.2005.10.015)

For an attempted counterexample, the next unresolved construction requirement is an upper bound for all nearby alternative squarefree patterns, together with enough mass spread across each shrinking interval to give the same positive linear increment on both sides. This argument gives a specific reason that control of a single expansion cannot supply those two estimates.
