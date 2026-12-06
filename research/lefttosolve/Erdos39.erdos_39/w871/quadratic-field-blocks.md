# A limitation of nested quadratic graphs

For an odd prime power $q$, the parabola $x\mapsto(x,x^2)$ over any extension field of $\mathbb F_q$ is Sidon in its additive square. An ordered nonzero difference determines $x-y$ from its first coordinate and $x+y$ from the quotient of its second coordinate by its first. One possible all-scale approach would use a nested flag of $n$-dimensional input spaces and reserve almost $n$ output coordinates for their squares. The following elementary obstruction explains a loss in this approach.

Let $K$ be a field containing $\mathbb F_q$, let $U$ be an $n$-dimensional $\mathbb F_q$-subspace containing 1, and let $W$ be the span of its products. Write $m=\dim W$. If $m<3n/2$, then $W$ is a subfield of $K$.

To prove this, write $U^*=U\setminus\{0\}$ and $Q=U^*/U^*$. For any $z=x/y\in Q$, both $xU$ and $yU$ lie in $W$. Their intersection has dimension at least $t=2n-m>n/2$. Rescaling shows that $U\cap zU$ has dimension at least $t$ as well. For $z,w\in Q$, the spaces $U\cap z^{-1}U$ and $U\cap wU$ meet in a nonzero $a$. Then $za$ and $a/w$ belong to $U^*$, so $zw\in Q$. Replacing $wU$ by $w^{-1}U$ gives a nonzero $a$ for which both $za,wa$ belong to $U$. Thus $z+w$ belongs to $Q\cup\{0\}$. This finite set contains the base field, is closed under negatives, and contains the inverse of each of its nonzero elements. It is a field containing $U$, hence contains $W$.

Write $h=\dim(Q\cup\{0\})$. Counting pairs of nonzero elements of $U$ by their ratio gives

$$
(q^h-1)(q^t-1)\le (q^n-1)^2.
$$

If $h\ge m+1$, the left side is at least $(q^{m+1}-1)q^{t-1}=q^{2n}-q^{t-1}>(q^n-1)^2$, since $1\le t\le n$. Thus $h\le m$, proving $W=Q\cup\{0\}$. The strict threshold is relevant. For $U=\operatorname{span}(1,x)$ with $x$ of degree at least four, the product span has dimension three and is not a field. This small-doubling phenomenon is related to the linear Kneser theorem of Hou, Leung and Xiang. [Published paper](https://doi.org/10.1006/jnth.2002.2793)

Now let $U_1\subset U_2\subset\cdots$ be an infinite flag with $1\in U_1$ and $\dim U_n=n$. Infinitely many $n$ satisfy $\dim\langle U_nU_n\rangle\ge3n/2$. Otherwise all sufficiently late product spaces would be nested finite subfields. Their degrees grow without bound, so they strictly increase at infinitely many adjacent steps. At a jump their degrees satisfy $m_n\ge2m_{n-1}\ge2(n-1)$ by the tower law, contradicting $m_n<3n/2$ for $n\ge4$.

In odd characteristic the span of the individual squares equals the product span by polarization. A scheme reserving a full coordinate box for each of the input and squared-output spans therefore reserves at least $q^{5n/2}$ joint positions for $q^n$ parabola marks along infinitely many flag levels. Its mark exponent relative to this reserved capacity is at most $2/5$ there. The estimate concerns this full-box allocation. Counting its capacity does not bound the density of other integer embeddings or of a Sidon set itself.
