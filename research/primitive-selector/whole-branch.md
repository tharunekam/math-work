# Failure of the selected first root at every depth for primitive inputs congruent to 7 modulo 8

**Theorem.** For each integer $k\ge1$, put $E=2\cdot5^{2k-1}$. There are natural numbers $n,x,y$ such that

\[
 9^E\le n<9^{25E},\qquad n\equiv7\pmod8,\qquad v_5(n-1)=2k,
 \qquad n=3^2+1^2+x^2+y^2.
\]

For these inputs there are no natural numbers $c,d,u,v$ for which

\[
 n=1+4^c25^d+u^2+v^2.
\]

Thus the maximal 5-adic selector has depth exactly $k$ and selects exponent $b=0$. Its entire first-root branch fails. The displayed representation uses the alternative allowed first root 3 and second root 1, so its four coordinates have gcd 1. The family diagnoses a pointwise failure of this particular selector. The original universal Sun conjecture remains open.

## Two chains of primes

A prime $q\equiv3\pmod4$ occurs with even valuation in every positive sum of two squares. Indeed, if it divides such a sum then it divides both coordinates, since $-1$ is a quadratic nonresidue modulo $q$. Dividing by $q^2$ gives the valuation assertion.

Start two chains with $3,7$ and $3,31$. In each, a prime $q$ immediately following $p$ will satisfy

\[
 q\equiv3\pmod4,\qquad \operatorname{ord}_q(25)=p,\qquad
 s_q=v_q(25^p-1)\text{ is odd}.
\]

For the starting edges, $25^3-1=2^3\cdot3^2\cdot7\cdot31$, and neither 7 nor 31 divides $25-1$. To continue from any $p$ in either chain, take a prime $q\equiv3\pmod4$ that occurs to an odd power in
\[
 F_p=1+5+\cdots+5^{p-1}=(5^p-1)/4.
\]
Such a prime exists since $F_p\equiv p\equiv3\pmod4$. It does not divide $5-1$, so the order of 5 modulo $q$ is $p$, and squaring preserves this odd order. Since $q$ divides $5^p-1$ and is odd, it does not divide $5^p+1$. Hence $s_q=v_q(F_p)$ is odd. Also $q\ge2p+1$, since $p\mid q-1$ and $q-1$ is even. The chains are disjoint after 3: a common prime would have a unique parent, its order of 25, and tracing parents would force the first edges to agree.

For later use, for every edge, including both starting edges,
\[
 q^{s_q+1}\le 5^{2p}.
\]
For a constructed edge this follows from $q^{s_q}\le F_p<5^p$ and $s_q+1\le2s_q$. For the two starting edges it follows directly from $s_7=s_{31}=1$.

## Congruences that force divisibility of the exponent

Write $a_0=-3$ and $a_1=-2$. For channel $c=0$ use the chain through 7, and for $c=1$ use the chain through 31. Truncate each just when its product $L_c$, including the starting 3, first exceeds $E+3$. For an integer $R$ impose
\[
 R\equiv1\pmod9,\qquad
 R\equiv4^c25^{a_c}\pmod{q^{s_q+1}}
\]
for every prime $q\ne3$ in its truncated channel. Negative powers of 25 here mean multiplicative inverses modulo the indicated prime power.

Suppose $R-4^c25^d=u^2+v^2$ for $c=0$ or 1 and $d\ge0$. The cycle of $25^d\pmod9$ is $1,7,4$. For $c=0$, any $d\not\equiv0\pmod3$ makes the residual divisible by 3 exactly once. For $c=1$, the same holds for $d\not\equiv1\pmod3$. Both contradict the sum of two squares. This also excludes a zero residual in the indicated cases, since it would have to be zero modulo 9. Therefore $3\mid d-a_c$ in either channel.

For an edge $p\longrightarrow q$, assume $p\mid d-a_c$ and set $t=(d-a_c)/p>0$. If $q\nmid t$, factor
\[
 25^{d-a_c}-1=(25^p-1)(1+25^p+\cdots+(25^p)^{t-1}).
\]
The second factor is $t\pmod q$, so the left side has exact valuation $s_q$. The congruence prescribed for $R$ implies $R-4^c25^d$ has the same exact odd valuation: the factor $4^c25^{a_c}$ is a unit at $q$. This is impossible. Thus $q\mid t$ and in particular $q\mid d-a_c$. Induction proves $L_c\mid d-a_c$ since its primes are distinct. As $d-a_c>0$,
\[
 d\ge L_c+a_c\ge L_c-3.
\]

## Imposing a positive alternative representation

Take $R=9+x^2+y^2$. In addition to the preceding congruences require
\[
 R\equiv6\pmod8,\qquad R\equiv25^k\pmod{5^{2k+1}}.
\]
We show that $x,y$ can satisfy all of them at once.

For any odd prime $q$, every nonzero residue $t\pmod q$ is a sum of two squares. The set of squares and the set of $t$ minus a square each have $(q+1)/2$ elements in the field, so they intersect. At least one coordinate is a unit. A solution lifts to any prescribed residue modulo $q^h$ above $t$: at each stage change a unit coordinate $z$ by $j q^i$, which changes the next digit of its square by $2zj$.

At 8 use $x\equiv1,y\equiv2$, and at 9 use $x\equiv1,y\equiv0$. At 5 the required value of $x^2+y^2$ is $25^k-9\equiv1\pmod5$, so the lifting argument applies. At the other primes the required residue is $4^c25^{a_c}-9\pmod q$. Its nonvanishing follows from these two factorizations.

* In channel 0 the excluded prime divisors divide $9\cdot25^3-1=374\cdot376=2^4\cdot11\cdot17\cdot47$. The only candidates congruent to 3 modulo 4 are 11 and 47. The orders of 25 at $11,23,47$ are respectively $5,11,23$. Neither chain contains 5, so neither contains 11, 23 or 47. To check the orders directly, use $3^5\equiv1\pmod{11}$, $2^{11}\equiv1\pmod{23}$, and Fermat's theorem applied to $5^{46}\pmod{47}$. In each case the asserted order is prime and $25\not\equiv1$.
* In channel 1 the excluded prime divisors divide $9\cdot25^2-4=73\cdot77=7\cdot11\cdot73$. This channel omits 7 by disjointness and omits 11 by the preceding order calculation.

The Chinese remainder theorem now gives residue classes for both $x$ and $y$ modulo
\[
 M=8\cdot9\cdot5^{2k+1}
   \prod_{c=0,1}\ \prod_{q\ne3\text{ in channel }c}q^{s_q+1}.
\]
Choose $0\le y<M$ and $3^E\le x<3^E+M$ in these classes. Put $n=R+1$. This ensures $n\ge9^E$ and the claimed congruences and representation.

## Bounding the CRT modulus and closing every depth

For $k\ge3$, $E\ge6250$. Let $P_c$ be the penultimate prime of channel $c$. The product through $P_c$ is at most $E+3$. If $P_c$ lies after the second prime, its preceding product is at least 21 or 93, respectively. If $P_c$ is the second prime, it equals 7 or 31, and the following bounds still hold because $E\ge6250$. Thus
\[
 P_0\le(E+3)/21,\qquad P_1\le(E+3)/93.
\]
The sum of the predecessor primes for a channel is less than $2P_c$, since each prime more than doubles its predecessor. The prime-power bound above gives, with natural logarithms,
\[
 \log M < \log72+(2k+1)\log5+
 4\log5\,(E+3)(1/21+1/93)<E.
\]
Indeed $4\log5<8$, $1/21+1/93<1/16$, and $log72+(2k+1)\log5<E/4$ for $k\ge3$, by direct comparison at 3 and the factor-25 growth of $E$. Consequently $M<3^E$.

For $k=2$, $E=250$. Both chains stop at the successor of their second prime. The preceding products are 21 and 93, and the next prime is at least 15 or 63 respectively. Hence
\[
 M\le 72\cdot5^5\cdot7^2\cdot31^2\cdot5^{2(7+31)}<5^{95}<3^{250}.
\]

In both cases $n=10+x^2+y^2<6\cdot9^E<25^E<9^{25E}$. If $R=4^c25^d+u^2+v^2$, then $c\ge2$ is impossible: $R\equiv6\pmod8$, and 6 is not a sum of two square residues modulo 8. For $c=0,1$, the size of $R$ yields $d<E$, contradicting $d\ge L_c-3>E$.

Finally, if $k=1$, $E=10$ and the two chains stop at 7 and 31, with $L_0=21,L_1=93$. Then $M=72\cdot125\cdot49\cdot961<10^9$. Our choice gives $n<5\cdot10^{18}<25^{18}<9^{250}$. An admissible exponent would satisfy $d<18$, whereas the divisibility argument gives $d\ge18$ even in the shorter channel. This also excludes every first-root-1 representation.

Since $n\equiv1\pmod{25^k}$ and 9 has order $E$ modulo $25^k$, the selector's unique exponent with $0\le b<E$ is 0. The lower and upper bounds on $n$ give maximal depth $k$. All inputs so constructed are distinct across depths, since their 5-adic valuations $v_5(n-1)=2k$ are distinct.
