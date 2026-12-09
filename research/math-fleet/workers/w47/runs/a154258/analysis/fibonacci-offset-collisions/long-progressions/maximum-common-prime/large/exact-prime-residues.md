# Exact starting residues of the odd six-term family

For the verified six-term family with index $j\ge0$, write $t=j+2$. Its first Fibonacci offset and its spacing are
$
x=F_{6t-1}+F_{3t-2}^2,\qquad d=F_{6t}.
$
Fix a prime $q$, and let $r$ be the least positive index for which $q\mid F_r$. Among the parameters for which $q\mid d$, the possible $x\bmod q$ are exactly the following.

| Rank $r$ | Starting offsets modulo $q$ |
| --- | --- |
| Odd | $2,-2$ |
| $r\equiv2\pmod4$ | $2,14/5$ |
| $4\mid r$ | $2,-14/5$ |

For $q=5$, the rank is five, so the first row applies. For $q=2$ and $q=3$ the two displayed residues coincide. For each $q\ge5$ they are distinct. Every displayed residue is realized with arbitrarily large initial value and step. Translating the six inputs by a fixed odd prime $p$ translates the table by $p$.

## Fibonacci rank

A Fibonacci pair modulo $q$ has a positive period, so the least positive zero index exists. The divisibility property
$
q\mid F_n\quad\Longleftrightarrow\quad r\mid n
$
follows from the strong divisibility identity $\gcd(F_n,F_r)=F_{\gcd(n,r)}$. If $q\mid F_n$, then $\gcd(n,r)>0$ is a zero index and cannot be smaller than $r$. Conversely $F_r\mid F_n$ for every multiple $n$ of $r$.

## The two possibilities at a given parameter

Put $m=3t$, $a=F_m$, $b=F_{m-1}$, and $\epsilon=(-1)^t=(-1)^m$. Cassini and the addition identities give
$
b^2+ab-a^2=\epsilon,\quad d=a(a+2b),\quad x=2(a^2-ab+b^2).
$
If $q\mid d$ and $r\mid 3t$, then $a=0\pmod q$, $b^2=\epsilon$, and $x=2\epsilon\pmod q$. If $r\nmid3t$, then $a\ne0\pmod q$, so $a=-2b\pmod q$. It follows that $-5b^2=\epsilon$ and $5x=-14\epsilon\pmod q$. For $q=5$ this second case is impossible.

## Necessity and realization

Throughout this step $r\mid6t$.

* If $r$ is odd, $r\mid3t$. Choose $t$ to be arbitrarily large odd or even multiples of $r$ to realize both signs of $2$.
* If $r=2s$ with $s$ odd, then $s\mid3t$. An even $t$ makes $r\mid3t$ and gives $x=2$. An odd $t$ makes $r\nmid3t$ and gives $5x=14$. Even multiples of $r$ and odd multiples of $s$ supply both alternatives.
* If $r=4s$, then $t$ is even. Thus $r\mid3t$ gives $x=2$ and $r\nmid3t$ gives $5x=-14$. Multiples of $r$ realize the former, and $t=2s(2k+1)$ realizes the latter.

The residues $2,-2$ can coincide only at 2. The equation $5\cdot2=14$ forces a divisor of 4. The equation $5\cdot2=-14$ forces a divisor of 24. These account for all collisions in the table.

The accompanying independent replay enumerates the complete Fibonacci pair orbit for each of the 1,229 primes through 9,973. It finds 408 odd ranks, 412 ranks congruent to two modulo four and 409 divisible by four. Each calculated starting-residue set agrees with the table. The mathematical argument above gives the exact classification. The current Lean source SixStepPolynomial.lean formalizes its quartic prerequisite.
