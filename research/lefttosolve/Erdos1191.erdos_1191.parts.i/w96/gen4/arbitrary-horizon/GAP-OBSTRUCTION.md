# Long intervals of forbidden gaps in prescribed Sidon prefixes

For every sufficiently large integer $f$, there is a Sidon set $F$ of $f$ natural numbers, with $\max F=O(f^3)$, and a positive integer $L$ such that

$$
 [1,L]\cap\mathbb Z\subseteq \{b-a:a,b\in F,\ a<b\},
 \qquad
 L\ge\left(\frac{2}{3\sqrt3}-o(1)\right) f^{3/2}.
$$

If $F$ is the prescribed initial segment of a longer strictly increasing Sidon sequence, all distinct later entries have distance at least $L+1$. The $j$th new entry, counting from one, is at least $\max F+j(L+1)$. Its distance to the final old entry and each subsequent adjacent difference must exceed $L$. Consequently every digit width $1\le m\le L+1$ in the accompanying prescribed-prefix extension has exactly $m-1$ forbidden positive gaps. These are worst-case statements about prescribing the prefix.

## A cyclic ruler with explicit differences

Take an odd prime $p$, a primitive root $g$ modulo $p$, and $M=p(p-1)$. For $0\le i<p-1$ let $c_i\in\mathbb Z/M\mathbb Z$ have residues $i\pmod{p-1}$ and $g^i\pmod p$. Write $C=\{c_i\}$. For $d\ne0\pmod M$, the congruence $c_i-c_j=d$ has one solution if $p\nmid d$ and $(p-1)\nmid d$, and no solution otherwise. Indeed, writing $r=g^{d\bmod(p-1)}$, the two component equations for $u=g^i,v=g^j$ become $u=rv$ and $u-v=d\pmod p$. When $r\ne1$ and $d\ne0\pmod p$, they give $v=d/(r-1)$ and $u=rv$, uniquely determining the indices. If either condition fails, a component equation fails or the indices agree. Thus all nontrivial ordered differences occur at most once.

Shift $C$ by a uniform cut $s\in\mathbb Z/M\mathbb Z$. Take the ordinary representatives $F_0=\{(c_i-s)\bmod M\}\subset[0,M)$. All positive integer differences in $F_0$ are distinct. Distinct unordered pairs with the same sum, including doubles, would give a repeated nonzero ordinary difference by rearrangement. Thus $F_0$ is Sidon.

Set $L=\lfloor p^{3/2}/\sqrt2\rfloor<M$. For each $1\le d\le L$ admitting the unique modular representation $c_i=c_j+d$, the positive integer gap $d$ disappears exactly when the translated representative of $c_j$ belongs to $[M-d,M)$. As $s$ varies there are exactly $d$ such cuts. There are at most $\lfloor L/p\rfloor+\lfloor L/(p-1)\rfloor$ missing modular residues in this range. Averaging therefore gives a cut for which the number $R$ of missing ordinary gaps in $[1,L]$ satisfies

$$
 R\le\left\lfloor\frac Lp\right\rfloor+\left\lfloor\frac L{p-1}\right\rfloor+
 \frac{L(L+1)}{2p(p-1)}=\frac p4+O(\sqrt p).
$$

## Filling missing differences

Suppose a current $k$-point Sidon set $A$ does not realize the positive difference $d$. Adjoin $x,x+d$. Let $S$ denote the old pair sums, of size $k(k+1)/2$. The mixed pair sums are $x+T$ with $T=A\cup(d+A)$, whose $2k$ elements are different since $d$ is missing. The three sums with two new endpoints are $2x+E$ for $E=\{0,d,2d\}$. Each of the three families is internally collision-free. A collision across two families with different coefficients of $x$ forbids at most one integer $x$ per pair of constants. Together these collisions forbid at most $(2k+3)|S|+6k$ values. Overlap of a new endpoint with an old mark forbids at most $2k$ further values. Thus some integer

$$
 0\le x\le T(k)=(2k+3)k(k+1)/2+8k
$$

adjoins both entries while preserving the Sidon property. The interval starts at zero at every stage, without accumulating its length. Each inserted endpoint is at most $T(k)+L$. One may equally use any translate of this interval.

Correct each of the initially missing gaps if it is still missing. At most $R$ corrections are needed, so the resulting cardinality $f_0$ obeys $p-1\le f_0\le p-1+2R\le 3p/2+O(\sqrt p)$. All differences $1,\ldots,L$ occur. The span is $O(p^3)$, since all old marks lie below $M$ and every insertion is at most $T(f_0)+L$. Taking the construction along primes alone already gives $L\ge(2/(3\sqrt3)-o(1))f_0^{3/2}$.

## Prescribing the exact cardinality

For target $f$, choose the largest prime $p\le(2/3)(f-f^{3/4})$. The prime number theorem implies $p\sim(2/3)f$. Indeed, every fixed relative interval below a sufficiently large real number contains a prime. The margin $f^{3/4}$ absorbs the uniform $O(\sqrt p)$ error, so $f_0\le f$ eventually.

A new singleton $y$ contributes $y+A$ and $2y$ to the sum family. For a $k$-point Sidon set the same count excludes at most $(k+1)k(k+1)/2+2k$ values through old–mixed, old–double, mixed–double, and endpoint collisions. Choose $y$ from zero through this bound to fill one position at a time. The final set has exactly $f$ elements and remains in $[0,O(f^3)]$. All previously represented differences remain. Finally

$$
 L=\frac{p^{3/2}}{\sqrt2}+O(1)
   =\left(\frac{2}{3\sqrt3}+o(1)\right)f^{3/2}.
$$

The construction is effective by trial division and checking the indicated finite alternatives. The accompanying script builds finite examples and independently enumerates their ordinary pair sums and differences.

For example, the prime $101$ gives $L=717$. A minimizing cut has 21 missing gaps, which the script supplies with 42 extra marks. The resulting 142-point base can be padded to 150 points. A direct check then finds 11,175 different positive gaps and 11,325 different unordered sums, including doubles. Run the script with the argument `--self-test` to reproduce the seven examples in the JSON receipt.

The classical infinite perfect difference problem asks for every positive integer to occur exactly once as a gap. Cilleruelo and Nathanson construct infinite examples with large counting functions. The finite statement here controls the number and span of marks simultaneously with a guaranteed initial interval of gaps. [Cilleruelo and Nathanson, *Perfect difference sets constructed from Sidon sets*, Combinatorica 28 (2008), 401–414](https://doi.org/10.1007/s00493-008-2339-4)
