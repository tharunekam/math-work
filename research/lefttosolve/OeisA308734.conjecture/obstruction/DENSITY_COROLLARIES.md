# Consequences for the size of offsets and for fixed progressions

These arguments use the distinct-exponent count $H$ of POSITIVE_DENSITY.md. The all-eight-classes theorem there was independently reviewed at SHA-256 12d46793a6881a045010cd96496805a5b330328255ba278b8d0142651381fa01. The arguments below are further deductions by the obstruction researcher and have not received that independent review.

## A lower bound for the necessary offset on a positive proportion

Fix $r\bmod8$ and take the corresponding $D_r$ and $\delta_r$ from the density theorem. There are $O_r((1+\log B)^{D_r})$ candidate exponent tuples with $S=4^a9^b+4^c25^d\le B$ in this residue class. For each tuple, the Landau–Ramanujan upper bound gives $O(X/\sqrt{\log X})$ values of $n\le X$ for which $n-S$ is a nonnegative sum of two squares. The implied constant is absolute for $S\le X$. A union bound shows that the number admitting any such offset is at most
$$
 C_r(1+\log B)^{D_r}X/\sqrt{\log X}.
$$
Take $B=\exp(c_r(\log X)^{1/(2D_r)})$ and choose $c_r>0$ so small that $C_r(2c_r)^{D_r}<\delta_r/2$. For all sufficiently large $X$, at least $\delta_rX/2$ integers in class $r$ have the density theorem's many representations and require $S>B$ in every one. For $r=7$ the exponent is $1/4$. This complements the larger offset growth along a possibly sparse sequence in REQUIRED_OFFSET_HEIGHT.md.

## Positive lower density in a fixed admissible progression

Fix $M\ge1$ and $s\bmod M$. Suppose that each prime $q>3$ with $q\equiv3\bmod4$ and $q^2\mid M$ satisfies $q^2\nmid3^{q-1}-1$ or $q^2\nmid5^{q-1}-1$. Then for all sufficiently large $X$, at least $\delta_{M,s}X$ integers $n\le X$ in this progression satisfy $H(n)\ge c_{M,s}(\log X)^{3/2}$ for some positive constants depending on $M,s$. The non-Wieferich condition is needed here only for bad primes occurring with exponent at least two. The independent enumerations alongside FINITE_PRIME_LIFTING.md verify it whenever these primes are at most $10^8$.

Choose any positive representative of $s$, divide out its maximal power $4^h$, and use FINITE_PRIME_LIFTING.md on the quotient with only the bad primes whose squares divide $M$. Its two free exponents can be made arbitrarily large independently by multiples of the final period. Before fixing them, take $b_0,d_0$ with $2b_0\ge v_3(M)$ and $2d_0\ge v_5(M)$. The proof of the local congruence corollary there applies. Additional odd prime divisors of $M$ to exponent one require no precondition because every residue in their prime field is a sum of two squares, by intersecting two subsets of size $(q+1)/2$. Rescale by $4^h$. We obtain fixed exponents $a,c$ and fixed positive $C=4^a9^{b_0}$ and $V_0=4^c25^{d_0}$, with a positive sum of two squares $D\equiv s-C-V_0\bmod M$. A local coordinate may be increased by $M$ to make this norm positive. Set $L=\varphi(M)$. For $u,v\ge1$,
$$
 C9^{Lu}\equiv C,\qquad V_0\,25^{Lv}\equiv V_0\pmod M .
$$
Euler's theorem applies on prime-power components coprime to each base, and the corresponding power already vanishes on its nonunit component by the preceding choice of $b_0,d_0$.

Let $Q=CM$ and take $T$ as in POSITIVE_DENSITY.md. Its subset $T_1(Q)=\{t\in T:t\equiv1\bmod Q\}$ has counting function comparable to $Y/\sqrt{\log Y}$. Indeed removing the finitely many primes $p\mid Q$ with $p\equiv1\bmod4$ by inclusion–exclusion multiplies the leading coefficient of the asymptotic for $T(Y)$ by the positive product $\prod_p(1-1/p)$. The residues of the remaining elements of $T$ form a multiplicatively closed subset of the finite group of units modulo $Q$ containing the identity, hence a subgroup. For each occurring residue $i$, fix a member of $T$ representing its inverse. Multiplying by this fixed member sends each original residue to 1. The finite set of multipliers has bounded size and maximum, so the lower bound follows. The upper bound and the shifted-pair bound follow by inclusion in $T$.

Use the auxiliary subset of positive integers
$$
 A=\{D(t-1)/C:t\in T_1(Q),\ t>1\}.
$$
It has $A(Y)\asymp Y/\sqrt{\log Y}$ and $A(Y/2)\gg A(Y)$ by an affine change of variable. For a pair difference $j$, its preimage difference is $j'=Cj/D$. Unless this is an integer the pair count vanishes. Otherwise $j'/\varphi(j')\le(C/\varphi(C))\,j/\varphi(j)$ since all prime divisors of $j'$ divide $Cj$. The one-endpoint shifted-pair bound for $T$ thus also holds for $A$, with an implied constant depending on $C,D$.

Apply Radomskii's Theorem 1.1 to $A$ and the single base $9^L$. On a positive proportion of integers $w$ there are $\gg\sqrt{\log X}$ distinct $u$ such that $w=D(t-1)/C+9^{Lu}$. On restricting to $w\le (X/2-D)/C$, the integers $m=D+Cw\le X/2$ form a set of size $\gg X$. Their identities $m=Dt+C9^{Lu}$ have $Dt$ a sum of two squares and $Dt\equiv D\bmod M$. Now translate by all $V_0\,25^{Lv}\le X/2$ with $v\ge1$. There are $\asymp\log X$ choices. The same bounded-multiplicity averaging as in POSITIVE_DENSITY.md gives $\gg X$ integers with $\gg\log X$ good translates. All are $s\bmod M$, and each has the asserted multiplicity. The constants are allowed to depend on the progression, and the result does not exclude individual exceptions.
