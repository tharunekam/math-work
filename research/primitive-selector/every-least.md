# Every prescribed minimum on the first-root-one branch

Fix a nonnegative integer $D$. At every sufficiently large maximal selector depth $k$ there is an integer $n\equiv7\pmod8$ for which the least second exponent among first-root-one representations is exactly $D$. The representation attaining this minimum has restricted roots $1$ and $5^D$, so its four coordinates have gcd one.

Set $T=25^D$. For each pair $c\in\{0,1\}$ and $0\le d<D$, write $s=4^c25^d$. Then $s<T$. Assign these pairs distinct primes $q\equiv3\pmod4$ greater than $4\cdot25^{D+1}$. The growing prime chain starting at 7 supplies them. Require $R\equiv s+q\pmod{q^2}$. If $R=s+u^2+v^2$, the binary norm would be divisible by $q$ and indivisible by $q^2$, a contradiction. The additional condition $R\equiv6\pmod8$ excludes every $c\ge2$ by the three possible square residues modulo eight. These conditions exclude every $d<D$.

Construct $R=T+x^2+y^2$. At the prime assigned to $s$, the local norm target $s+q-T$ lies strictly between zero and $q$. The odd-prime binary norm theorem and its digit lift give coordinates modulo $q^2$. At eight use $x\equiv1$, $y\equiv2$, and $T\equiv1$. At five choose $k>D$ and use
\[
25^k-25^D=25^D(25^{k-D}-1).
\]
The parenthesized factor is a unit modulo five. Lift it as a binary norm modulo $5^{2k+1}$, then multiply both coordinates by $5^D$. This gives $R\equiv25^k\pmod{5^{2k+1}}$.

Let $C_D$ be the product of the assigned prime squares, with $C_0=1$, and set $M=8\cdot5^{2k+1}C_D$ and $E=2\cdot5^{2k-1}$. For all sufficiently large $k$, $M<3^E$ because $C_D$ is fixed. CRT gives $3^E\le x<3^E+M$ and $0\le y<M$ satisfying all local conditions. Put $n=1+R$. For large $k$ we have $25^D\le9^E$, $x<2\cdot3^E$, and $y<3^E$. These imply $9^E\le n<9^{E+1}\le9^{25E}$. Also $v_5(n-1)=2k$. The input therefore has maximal selector depth $k$, and its selected first root is 1. It attains the proposed minimum with $c=0,d=D$, and the preceding congruences exclude every smaller exponent.

For any fixed $B$, take the maximum of the finitely many depth thresholds for $D=0,\ldots,B$. At every depth above this threshold the $B+1$ minima occur on different inputs, since a minimum is unique. The [all-depth failure theorem](../../lemmas/PrimitiveEveryDepth.lean) supplies a further represented input at that same depth for which the first-root-one branch never succeeds. The [quantitative construction](positive-delay.md) separately treats how fast a minimum can grow with the size of an input.
