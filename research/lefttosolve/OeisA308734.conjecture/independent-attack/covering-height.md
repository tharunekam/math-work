# The prime cost of covering the class-7 offsets

Let $n\equiv7\pmod8$. The compatible restricted offsets are the numerical values

$$
E=\{9^b+25^d,\ 4\cdot9^b+25^d,\ 9^b+4\cdot25^d:b,d\ge0\}.
$$

A prime cover of a finite test set $S\subset E\cap[1,n)$ is a set $P$ of primes $q\equiv3\pmod4$ such that every $n-s$ for $s\in S$ has odd valuation at some $q\in P$. A counterexample must admit such a cover for all its compatible offsets. The number of primes in a cover and the size of their product can exceed what is practical for prescribing a congruence class for $n$.

## An unconditional product bound with no modulus assumption

Set $H=2^{38}$. For every $n>H$ with $n\equiv7\pmod8$, every prime cover $P$ of $S=E\cap[1,H]$ satisfies

$$
\sum_{q\in P\setminus\{3,7,11\}}\lfloor\log_2 q\rfloor\ \ge\ 58.
$$

In particular $\prod_{q\in P\setminus\{3,7,11\}}q\ge2^{58}$. The result holds even if the three primes $3,7,11$ are granted to the covering procedure for free. It concerns all three dyadic shapes and all possible choices of the remaining primes, including primes chosen after seeing $n$.

**CRT consequence.** Suppose a construction prescribes $n$ modulo an integer $M$ with $8\prod_{q\in P}q^2\mid M$. An odd valuation $e$ certified directly by a congruence modulo $q^{e+1}$ requires at least $q^2$ in the modulus. The preceding theorem forces $M\ge2^{119}$. Consequently no such certificate with $M\le n$ can cover even the test set anywhere in $2^{38}<n<2^{119}$. More generally, under $M\le n^A$ with $A>0$, one must have $n\ge2^{119/A}$. An actual integer can be smaller than the product of its obstruction primes or the least common multiple of their squares. A small residue of a much larger modulus, and a counterexample with that property, remain possible. This is not a verification of Sun's conjecture throughout this interval.

### Reproducible finite proof

There are 310 distinct test offsets. Their 42,711 distinct positive pairwise differences have a total of 13,539 distinct prime divisors $q>3$ with $q\equiv3\pmod4$. An inert prime outside this list, apart from 3, can divide at most one of the residuals, since two would give $q\mid s-t$. The checker obtains the full list by deterministic trial division. It uses only the Python standard library.

For each of the $27\cdot7\cdot11$ triples $(r,j,k)$ of possible residues of $n$, form a surviving test set $U$ as follows. At 3 retain exactly those $s$ where $r-s$ is a unit modulo 3 or is a multiple of 9 but not of 27. These valuations are even. Give the cover every remaining offset at 3, including unknown valuations at multiples of 27. At 7 and 11, allow the cover to remove every $s$ with $s\equiv j\pmod7$ or $s\equiv k\pmod{11}$, regardless of its valuation. These relaxations can only assist the proposed cover. For each remaining prime $q$ set

$$
c_q=\lfloor\log_2q\rfloor,\qquad
w_q=\max_{a\bmod q}|\{s\in U:s\equiv a\pmod q\}|.
$$

Any covering tail must have $\sum w_q\ge |U|$, since removing a single residue class can cover at most $w_q$ test offsets. To lower-bound its cost, relax each available prime to a fraction in $[0,1]$, and allow an unlimited supply of additional capacity at rate $1/2$ offset per cost unit. Every prime with $w_q/c_q\le1/2$ is dominated by this additional supply. This covers all noncollision primes, which have $w_q\le1$ and $c_q\ge2$. For the 13,539 collision primes one may also discard in advance every residue class whose population in the original 310 offsets is at most $c_q/2$. This leaves 33 tail primes with any possibility of exceeding that rate.

In the fractional relaxation the minimum cost for obtaining $|U|$ units of capacity is obtained by using the rates $w_q/c_q>1/2$ in decreasing order, followed if needed by the unlimited rate $1/2$. Exchanging purchases from a lower rate to a higher available rate preserves capacity and reduces cost. Equivalently, for each $\lambda\ge1/2$ the necessary inequality

$$
|U|\ \le\ \lambda\sum_{q\in P\setminus\{3,7,11\}}c_q
              +\sum_{q\notin\{3,7,11\}}\max(0,w_q-\lambda c_q)
$$

gives the corresponding dual cost bound. The threshold rate in the decreasing ordering gives equality in the fractional calculation. All ratios and reported bounds in the checker are exact rational numbers.

The minimum among all core residues is $58/1$. One minimizing triple is $(7\bmod27,5\bmod7,7\bmod11)$, for which $|U|=46$. The frozen source is [verify_covering_height.py](verify_covering_height.py), SHA-256

~~~text
c454f38ea1f2d7c7dcf5a3e147bcb756da31bdf7ab03627a32ac3a39ed25bc41
~~~

Running that file with Python 3 prints

~~~text
offset cutoff: 274877906944
distinct offsets, differences, inert collision primes >3: 310 42711 13539
positive-penalty tail primes before fixing core residues: 33
free core (in addition to 3): (7, 11)
weakest lower bound on sum of floor(log2(q)) over tail primes: 58
minimizing core residues and remaining offset count: (7, 5, 7) 46
~~~

## A lower bound at every height for a fixed core followed by large primes

For this result a single surviving shape suffices to defeat a proposed cover of the full set $E$. Suppose that, in the shape $s=9^b+25^d$, a finite core $P_0$ leaves every pair

$$
b=b_0+Li,\qquad d=d_0+Lj,\qquad i,j\ge0
$$

unblocked. Here $b_0,d_0$ are nonnegative, $L\ge1$, and all three may be chosen for the actual input $n$. No uniformity in them is assumed in the inequality. For example $P_0=\{3\}$ always works with $b_0=2$, $L=9$, $0\le d_0<9$. If $n\not\equiv1\pmod3$, take $d_0=0$. Otherwise choose $25^{d_0}\equiv n-9\pmod{27}$, using that 25 generates the nine residues congruent to 1 modulo 3. The residual then has valuation exactly two at 3 on the whole coset. The [finite-prime lifting lemma](../obstruction/FINITE_PRIME_LIFTING.md) supplies other examples under its stated hypotheses.

Suppose the remaining primes $P_1$ all satisfy $q\ge Q$, where $2<Q\le n$, and put $g=\log Q$ with natural logarithms. Assume

$$
g\ \ge\ 4\bigl(\log2+(b_0+L)\log9+(d_0+L)\log25\bigr).
$$

If $P_0\cup P_1$ covers all positive residuals, then

$$
\sum_{q\in P_1}\log q\ \ge\ \frac{g^3}{16L^2\log9\log25}.
$$

Indeed, use the core-surviving powers with $\sqrt Q\le9^b\le Q/2$ and $25^d\le\sqrt Q$. The displayed size assumption gives at least $g/(4L\log9)$ choices of $b$ and at least $g/(4L\log25)$ choices of $d$. For the first count use interval length $(g/2-\log2)/(L\log9)$ minus one, and for the second use $(g/2-d_0\log25)/(L\log25)$. All these offsets are at most $Q$. For a fixed $b$ the sums are distinct. For different eligible $b$ they lie in disjoint intervals $[9^b,2\cdot9^b]$. Their residuals are positive, including when $Q=n$, since $s\equiv2\pmod8$. A prime $q\ge Q$ can cover at most one of these distinct positive offsets. Each necessary prime therefore costs at least $\log Q$.

In particular, if $\prod_{q\in P_1}q^e\mid M$ for $e\ge1$ and $\log M\le A\log n$, then the same assumptions require

$$
\log Q\le
\left(\frac{16AL^2\log9\log25}{e}\log n\right)^{1/3}.
$$

Thus a fixed soluble core with bounded coset parameters and only primes larger than $\exp(C(\log n)^{1/3})$ cannot cover at compact height when $C>(16AL^2\log9\log25/e)^{1/3}$ and $n$ is sufficiently large. One can apply the inequality again to any larger subcollection for which a surviving coset has actually been established. Its constant changes with the new period.

## A simultaneous-order requirement for the remaining primes

Keep the core coset. Suppose $P_1$ consists of $k\ge1$ primes $q>3$. For a positive integer $t$, assume

$$
9^{b_0+L(t-1)}+25^{d_0+L(t-1)}<n .
$$

For each $q\in P_1$ put $h_q=\operatorname{ord}_q(9^L)$ and $j_q=\operatorname{ord}_q(25^L)$. A cover of the $t$ by $t$ core-surviving exponent rectangle requires

$$
\sum_{q\in P_1}\frac1{\max(h_q,j_q)}\ \ge\ 1-\frac{k}{t}.
$$

For fixed $d$ the congruence $9^b\equiv n-25^d\pmod q$ permits at most one index class modulo $h_q$, hence at most $1+t/h_q$ of the $t$ possible $b$ indices. Interchanging the two bases gives the corresponding column bound. The total number of cells one prime can cover is at most $t+t^2/\max(h_q,j_q)$. Summing these bounds proves the inequality, even if two parameter pairs give the same numerical offset.

When $t\ge2k$, some tail prime has **both** $h_q,j_q\le 2k$, and divides

$$
\gcd\bigl(9^{Lh_q}-1,\ 25^{Lj_q}-1\bigr).
$$

When $t>2k$, a cover in which each tail prime is injective in at least one exponent direction on the rectangle is impossible, since a prime with either order at least $t$ can cover at most $t$ cells. In fact that last contradiction already holds for $t>k$. For fixed coset parameters and fixed $A,e>0$, the compact budget $\prod_{q\in P_1}q^e\le n^A$ forces $k/t\to0$ as $n\to\infty$ when $t$ is maximized under the displayed height constraint. Indeed $k!\le\prod_{q\in P_1}q$ implies $k=O_{A,e}(\log n/\log\log n)$, while $t$ grows as $\log n/(L\log25)$. The simultaneous-order condition is necessary; the argument supplies no upper bound on the aggregate covering power of all primes satisfying it.
