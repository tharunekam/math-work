# A common period for Pell covering congruences

Let $P_0=0$, $P_1=1$, and $P_{j+2}=2P_{j+1}+P_j$. Fix the parity $e$ of a proposed counterexample. Since $P_j\equiv j\pmod2$, only $s\not\equiv e\pmod2$ can leave an odd difference in $N-P_s-2P_t$.

## Precisely which primes have a given common period

Set $A=\left(\begin{smallmatrix}0&1\\1&2\end{smallmatrix}\right)$. For $k\geq1$, the identity $A^k=P_kA+P_{k-1}I$ follows by induction from $A^2=2A+I$. The period of the state $(P_j,P_{j+1})$ modulo $q$ is the order of $A$ modulo $q$, since $(0,1)$ and $A(0,1)=(1,2)$ form an integral basis. All odd-prime state periods are even by taking determinants.

Write $G_L$ for the greatest common divisor of the entries of $A^L-I$. For $L=2k$ put $T=A^k$. If $k$ is odd, the determinant of $T$ is $-1$, so Cayley–Hamilton gives $T^2-I=(\operatorname{tr}T)T$. The integer entries of $T$ have gcd one. If $k$ is even, the determinant is $1$, and $T^2-I=(2T-\operatorname{tr}(T)I)T=2P_k(A-I)T$. Right multiplication by the unimodular matrix $T$ preserves entry gcd and $A-I$ has entry gcd one. Thus

$$G_{2k}=\begin{cases}2P_k & k\text{ even},\\2(P_k+P_{k-1}) & k\text{ odd}.\end{cases}$$

The prime factors of $G_L$ are exactly the primes whose state periods divide $L$. An independent check uses $G_L=\gcd(P_L,P_{L+1}-1)$.

## Consequence of a complete cover

For each distinct odd prime $q$ in the cover, choose one residue $r_q$. Test every index residue pair $(s,t)$ modulo $L$ with $s\not\equiv e\pmod2$. A full cover requires some $q$ with $P_s+2P_t\equiv r_q\pmod q$ for every such pair. The Chinese remainder theorem gives one arithmetic progression satisfying $N\equiv e\pmod2$ and $N\equiv r_q\pmod q$ for all selected primes. For every $N$ in that progression and every eligible pair, $N-P_s-2P_t$ has a selected prime divisor. The difference can still be a prime if it equals that divisor.

For each selected $q$, the exceptional integers $q+P_s+2P_t\leq X$ number at most $(2+\lfloor\log_2 X\rfloor)^2$, since $P_j\geq2^{j-1}$ for $j\geq1$. The finite union of these sets has $O((\log X)^2)$ members. The CRT progression has positive natural density and thus contains infinitely many nonexceptional integers above five. Any such integer refutes both index conventions. An individual prize witness would still need the explicit integer and a composite certificate for each eligible difference.

## Necessary capacity tests

A complete cover must hit every row of any sample of the parity-eligible index classes. Index residue zero is also attained by the positive index $L$. For an assigned prime $q$, its capacity is bounded by the largest number of remaining sample shifts in one residue class modulo $q$. If the sum of these bounds is smaller than the number of remaining rows, those choices cannot extend to a cover. Branching on all nonempty residues of the next prime gives an exact, finite necessary-condition test. Choosing an empty class is dominated by choosing a nonempty class. A fit on sample rows still needs verification on the full $L$ by $L$ grid.

Trial division removes all prime factors up to $B$. Certified factors found beyond $B$ can also be removed. For the remaining cofactor $C$, the number of possible additional distinct primes is at most $K=\lfloor\log_{B+1}C\rfloor$. If one such prime hits $u$ sampled rows, then $u\leq1+\binom{u}{2}$. A pair of distinct sampled integer shifts $x,y$ can be hit by at most $\lfloor\log_{B+1}\gcd(C,x-y)\rfloor$ such primes. Adding these bounds over all pairs and then adding $K$ gives a conservative upper bound even without factoring $C$. The program uses integer division for these logarithms. An optional LP proposes weights. Only exact integer verification of the resulting weighted inequality may prune a branch.

## Lifting an uncovered pair to a larger period

Let $B$ be even, and fix $s$ and $t_0\bmod B$. For an odd prime $q$, its state period $D_q$ gives $d_q=D_q/\gcd(D_q,B)$. Inside $\mathbb F_{q^2}$, put $\alpha=1+\sqrt2$, $\beta=1-\sqrt2=-\alpha^{-1}$. Then $P_t=(\alpha^t-\beta^t)/(\alpha-\beta)$. As $t=t_0+Bj$ varies, the parity is fixed and $\alpha^t$ cycles through precisely $d_q$ values. Indeed $A^B$ diagonalizes with eigenvalues $\alpha^B$ and $\alpha^{-B}$, which have the same order. For a prescribed $P_t$, the value $\alpha^t$ solves a quadratic over the field. Each newly introduced prime $q$ therefore hits at most a fraction $2/d_q$ of these index lifts. If the sum of those fractions over the new primes is below one, at least one lift avoids them, while the base-period residues stay fixed. This gives an independent necessary condition on the periods of a complete system.
