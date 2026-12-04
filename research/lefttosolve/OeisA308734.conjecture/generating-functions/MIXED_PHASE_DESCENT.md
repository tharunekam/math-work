# Mixed 3- and 5-adic phases and the unit residual

Let $U=4^a9^b, V=4^c25^d, S=U+V$, and let $F(n)$ count the ordered nonnegative sextuples $n=S+x^2+y^2$. The following positive recurrence retains the free-root phases and their integer sizes. It gives an exact procedure for each input and identifies a barrier to using the local branches as an all-input proof.

## A positive recurrence with an elliptic variable

For the one-sided theta series $T(t,z)=\sum_{j\ge0} t^{j^2}z^j$ and $q\in\{3,5\}$, division of $j$ by $q$ gives
$$
 T(t,z)=\sum_{i=0}^{q-1}t^{i^2}z^i T(t^{q^2},t^{2qi}z^q).
$$
At mixed modulus $M=3^e5^f$, the free-root series in the phase $h\bmod M$, $0\le h<M$, is $t^{h^2}T(t^{M^2},t^{2Mh})$. Thus even a unit root retains its linear term after division. No assumption that its norm is divisible by 3 or 5 is needed, and the root zero occurs once.

For a fixed input $n$, partition the individual allowed $U\le n$ and $V\le n$ by their values modulo $M$, retaining the full exponents in each bucket. Start at $M=1$. A state is a pair of nonempty buckets with residues $u,v$ and a pair of least nonnegative free phases $x,y<M$ satisfying
$$
 u+v+x^2+y^2\equiv n\pmod M.
$$
Discard a state when the minima of the two buckets plus $x^2+y^2$ exceed $n$. For $M'=qM$, refine the buckets by their residues modulo $M'$ and replace $x,y$ by $x+iM,y+jM$, $0\le i,j<q$. Keep the same congruence and minimum test at $M'$. Each valid representation has exactly one child at every level since its four actual values have unique residues. The pruning is valid because all coordinates are nonnegative and the indicated cost is a lower bound. Conversely, once $M>\sqrt n$, each free root in a representation is its phase representative. Count the pairs of actual tower elements in each surviving bucket with $U+V=n-x^2-y^2$. The disjoint sum of these nonnegative counts is exactly $F(n)$ for either ordering of the mixed digits, including $F(0)=F(1)=0, F(2)=1$. This construction uses the actual tower sections even when their exponent periods grow.

## What happens on the unit branch

Take $e,f\ge1$. For every $R\bmod M$ with $\gcd(R,15)=1$, the untruncated congruence $x^2+y^2\equiv R\pmod M$ has **exactly $16M/15$ ordered residue pairs**. There are four solutions to each unit class modulo 3 and four modulo 5. In any such solution at least one coordinate is a unit at the prime in question. At an existing state with $q\mid M$, for every chosen lift $R'\bmod qM$ of $R\bmod M$, the next digits satisfy the single equation
$$
 2xi+2yj\equiv (R'-x^2-y^2)/M\pmod q.
$$
It has exactly $q$ solutions. This yields the displayed count by CRT and induction. It counts the unpruned states. Pruning by integer size, followed by the exact terminal carry, is essential.

An entire progression enters these states. If $n\equiv15\pmod{120}$, the class-7 dyadic pairs are $(a,c)=(0,0),(1,0),(0,1)$. For every one of these branches, $d\ge1$ implies $\gcd(n-S,15)=1$. Indeed $V\equiv1\pmod3$, $U\equiv0,1\pmod3$, $5\mid V$, and $5\nmid U$. For $b\ge1$ the residual is 2 modulo 3, requiring both free roots to be 3-units. The residual is always $\pm1\pmod5$, requiring exactly one free root to be a multiple of 5. The two possible orientations are included in the recurrence. The input $15=1+1+4+9$ needs $d=0$ since $25>15$. Exact arithmetic found a $d\ge1$ representation for every progression member from 135 through 1,999,935. This last finding covers only the stated finite interval.

## How much state information can be merged?

**Binary unit sections.** Fix $M=3^e5^f$ with $e,f\ge1$. Put $Z(j)=\#\{x,y\ge0:x^2+y^2=j\}$. The $\varphi(M)$ sequences $k\mapsto Z(Mk+r)$ indexed by $1\le r<M$, $\gcd(r,M)=1$, are linearly independent over the rationals. The same is true of their support indicators.

For each desired index $r$, solve $x^2+y^2\equiv r\pmod M$ by the unit calculation above. For each other unit index $s$ choose a distinct prime $p_s\equiv3\pmod4$ with $p_s\nmid M(s-r)$. Force
$$
 x^2+y^2\equiv r-s+p_s\pmod{p_s^2}.
$$
Every unit residue modulo $p_s$ is a sum of two squares there, by intersection of the square set with a translate of its negative, each of cardinality $(p_s+1)/2$. One nonzero coordinate lifts each specified residue to $p_s^2$. CRT in both coordinates, followed by a positive translate, gives $x^2+y^2=Mk+r$ with $k\ge0$. At that very $k$ every $Mk+s$ is $p_s\bmod p_s^2$, which precludes a binary norm. The resulting evaluation matrix is diagonal with positive diagonal entries. Consequently an exact fixed-dimensional linear digit recurrence for the *isolated binary count or support*, computing all its unit sections, cannot work as $e,f$ grow. An aggregate recurrence for the full restricted product could use different states and is outside this conclusion.

**Bounded tower offsets on a common low-digit input.** Let $B$ be large. For every choice of $e,f\ge1$, there are $\gg (\log B)^2$ different class-7 offsets $S_*\le B$ with the following property. Each $S_*$ is the uniquely successful distinct restricted offset at most $B$ for some represented $n>B$ with
$$
 n\equiv0\pmod{3^e5^f},\qquad n\equiv7\pmod8 .
$$
Here uniqueness concerns offset *values*, allowing more than one exponent tuple or free-root pair for that value. Larger offsets are unrestricted.

Take $S_*=9^b+25^d$ with $B^{1/2}\le 9^b\le B/2$, $25\le25^d\le B^{1/4}$. The choices give the asserted count of distinct values because the intervals $[9^b,9^b+B^{1/4}]$ are disjoint for distinct selected $b$. Also $S_*\equiv2\pmod8$ and $\gcd(S_*,15)=1$. Set $n=S_*+x^2+y^2$, require $x\equiv1, y\equiv2\pmod8$, and impose $x^2+y^2\equiv-S_*\pmod M$. For every other distinct class-7 offset $S\le B$, choose its own inert prime $p\nmid 15(S-S_*)$ and impose $x^2+y^2\equiv S+p-S_*\pmod{p^2}$. The same lifts and CRT give $p\parallel n-S$ at each forbidden offset. The remaining dyadic branches were already impossible modulo 8. All primes of the additional CRT conditions can be chosen independently of $M$. With $H=8M\prod p^2$, choose $H\le x<2H, 0\le y<H$, increasing $x$ by a fixed multiple of $H$ if necessary for $n>B$. Thus $n\asymp_B M^2$ as $M$ grows. This adapts the obstruction in [REQUIRED_OFFSET_HEIGHT.md](../obstruction/REQUIRED_OFFSET_HEIGHT.md) to simultaneous tower phases and a prescribed winning bounded offset.

In particular a selector seeing only these low input digits and the bound $B$ must retain all of the displayed offsets if it is to preserve at least one successful bounded offset on every input where one exists. The examples share even the 3- and 5-adic digits out to a combined modulus comparable to $\sqrt n$ up to $B$-dependent factors. Their sizes and higher digits may differ. They do not refute an adaptive rule using the actual input size, higher digits, or offsets above $B$.

## The remaining pointwise obligation

For clarity, the size condition in the unit recurrence can be stated entirely on finite modular circles. Take $M=15^h>2n$. For each allowed offset $S\le n$ write $R=n-S$, and let $\mathcal C_M(R)$ be the solutions to $x^2+y^2\equiv R\pmod M$ represented in the centered coordinate square. The full representation predicate holds exactly when at least one of these circles meets $[-\lfloor\sqrt n\rfloor,\lfloor\sqrt n\rfloor]^2$. Indeed a point in that box has norm at most $2n<M$ and hence its norm equals $R$; signs may be removed. Conversely every witness supplies such a point. This includes $R=0$.

A concrete sufficient route on $n\equiv15\pmod{120}$ would be to prove this central-box intersection for the $d\ge1$ circles for all sufficiently large progression members and bridge the remaining finite range. The count $16M/15$ per eligible unit circle gives no control over intersection with a box of side $O(\sqrt M)$ when $M\asymp n$. The CRT constructions show why the local count cannot identify the winning bounded offset. I have no pointwise intersection bound, including on this unit progression, or proof for the full Sun target.

## Reproducible checks

Run `python check_phase_recurrence.py` in this directory. [phase-verification.txt](phase-verification.txt) records equality of the two mixed-radix orders with direct natural-root counts, complete unit-fiber counts at five mixed moduli, constructive CRT isolation for eight different offsets at the same low digits, and the bounded progression test.
