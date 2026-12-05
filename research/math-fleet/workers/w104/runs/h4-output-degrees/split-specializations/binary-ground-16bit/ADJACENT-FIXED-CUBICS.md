# Fixed binary cubics with an adjacent pair of bits

Every $d=1+3\cdot2^L$, $L\ge1$, except $d=13$, and every $d=3+2^s$, $s\ge2$, has a geometrically integral ordered three-pair component defined over $\mathbb F_2$. In particular $x^d$ has differential uniformity at least six over every $\mathbb F_{2^m}$ satisfying
$$
     2^{m/2}\ge 2(d-3)^2(d-5)+9.
$$
The exclusion is exact in the sense that the Kasami power $13$ is APN in infinitely many odd degrees. These two forms, and their Frobenius multiples, cover every fixed binary cubic with a pair of adjacent occupied bit positions. The statement concerns the fixed integer exponent and eventual field degrees. The six ground inputs also exclude an ambient power whose restriction to a subfield has this exponent up to Frobenius, independently of its restriction away from that subfield.

## The common seed

The Mersenne exponent seven has a binary splitting field of constant degree one. Its three distinct generic translation pairs therefore give a binary triple. The genus bound already gives six inputs over $\mathbb F_{2^p}$ for every odd prime $p\ge13$, since $\sqrt{2^{13}}>73=2(7-3)^2(7-5)+9$. The seven-row [raw witness file](adjacent-witnesses.json) supplies the three smaller primes $p=3,7,11$. Thus every odd prime except possibly five can be used as a seed specialization. In particular, the six inputs are simple for exponent seven, since the formal derivative vanishes only at an input whose associated nonidentity third root of unity is rational. This cannot happen in an odd degree.

For the first family the local normal form bounds the ground splitting constant degree $c$ by a divisor of $2L$. If $p\mid L-1$ or $p\mid L+2$ with odd $p\ne5$, then $p\nmid L$, and $1+3\cdot2^L$ is seven or its inverse fourth-Frobenius rotation modulo $2^p-1$. In the latter case multiplication by four gives $4+3=7$. The formal derivative is $F_3^{2^L}$, where $F_j(X)=X^j+(X+1)^j$, so the six inputs remain simple. Their selected function field has constant degree dividing $\gcd(p,c)=1$. The case $L=1$ is the seed itself.

For the second family the odd part of $d-1$ is $1+2^{s-1}$ and its multiplicative order of two divides $2(s-1)$. The same local normal form therefore gives $c\mid2(s-1)$. An odd prime $p\ne5$ dividing $s-2$ or $s+1$ cannot divide $s-1$. The exponent $3+2^s$ is seven or its inverse squaring rotation modulo $2^p-1$, respectively. All inputs in an odd degree are simple for $3+2^s$: an odd-order element satisfying $\zeta^{2^{s-1}}=\zeta^{-1}$ cannot have nontrivial odd Frobenius period, since an iterate giving inversion generates an automorphism of even order on $\langle\zeta\rangle$. Equivalently $\gcd(2^m-1,2^{s-1}+1)=1$ for odd $m$. Thus the seed again gives binary descent. The case $s=2$ is seven.

## The only arithmetic alternatives

For $L>1$ take $n=L-1$. For $s>2$ take $n=s-2$. Failure of the preceding prime transfer forces both $n$ and $n+3$ to be positive and supported on the primes $2,5$. They are coprime, since their gcd divides three. If $n>1$, they must be a pure positive power of two and a pure positive power of five, in some order. If $n=2^a$, then $2^a+3=5^b$ implies $a<3$ modulo eight. Only $n=2$ works. If $n=5^b$, then $2^a=5^b+3\ge8$ forces $b$ odd modulo eight. Consequently every residual has one of the forms
$$
        n=1,\qquad n=2,\qquad n=5^b\quad(b\text{ odd}).
$$
We do not need to solve the exponential equation or bound $b$.

Modulo 13, $5^2=-1$. For $n=5^b$ with $b$ odd this gives $n=5$ or $8$ modulo 13. In the first family the resulting $L=n+1$ is $6$ or $9$ modulo 13. The $n=2$ case gives $L=3$. The raw file supplies the corresponding simple three-pair witnesses over the degree-13 field. In all these cases $13\nmid 2L$. The remaining $n=1$ gives $L=2$, exactly the Kasami exponent $13$.

For the second family the same residues give $s=7$ or $10$ modulo 13. The cases $n=1,2$ give $s=3,4$. Over this field a Frobenius rotation sends $3+2^s$ to $1+3\cdot2^{-s}$; its normalized first-family indices are therefore $6,3,10,9$, respectively. All four are certified in the file and none of these $s$ is one modulo 13. The prime descent argument applies again. This completes both exact families.

## Two arbitrary fixed gaps

Write a general fixed binary cubic as $D_{L,v}=1+2^L+2^{L+v}$, $L,v\ge1$. For every fixed $v$ all but finitely many $L$ give a binary three-pair component. For every fixed $L$ all but finitely many $v$ give one as well.

For fixed $v$, apply the [single-seed S-unit transfer](COFINITE-ODD-PART.md) with $r=1+2^v$ and negative shift $-(v+1)$. Its seed is $1+3\cdot2^v$, covered above unless $v=2$. When $v=2$ use $r=5$ and the positive shift one, whose seed is eleven.

For fixed $L$, the local constant bound is $c(D_{L,v})\mid2\operatorname{lcm}(L,v)$ because $\operatorname{ord}_{1+2^v}(2)\mid2v$. Use $v_0=1$ as the seed unless $L=2$, in which case $v_0=2$ gives the certified seed $21$. For every sufficiently large prime $p\nmid2Lv_0$, and every $v\equiv v_0\bmod p$, the seed exponents and their formal derivatives agree on $\mathbb F_{2^p}$. Exclude nonsimple inputs on the fixed seed component before counting. The target constant degree is coprime to $p$, so this gives arbitrarily many positive seed shifts in $v$. Two of them give the same fixed finite-prime $S$-unit argument as in the preceding note. The conclusion for each fixed row and column is qualitative and permits a cutoff depending on that fixed gap.

The constant-degree bound and the explicit three-pair threshold come from the [ground infinity normal form](../../../negative-powers/INTEGER-FULL-FIBRES.md) and the [projective complete-intersection estimate](../SPLIT-SPECIALIZATIONS.md), respectively.
