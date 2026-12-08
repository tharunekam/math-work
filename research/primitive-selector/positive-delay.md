# How large the second exponent can be when the selected first root works

**Paper proof.** Fix the first restricted root at $1$. For an input $n$ admitting such a representation, let $d_{\min}(n)$ be the least $d\ge0$ for which
$$
 n=1+4^c25^d+u^2+v^2,\qquad c,u,v\in\mathbb N.
$$
All logarithms below are natural.

**Theorem.** For every sufficiently large $k$, set $E=2\cdot5^{2k-1}$ and $D=\lfloor E/(100\log E)\rfloor$. There is a primitive represented input $n\equiv7\pmod8$ of maximal selector depth $k$, with selected first root $1$, for which $d_{\min}(n)=D$. Along this family,
$$
 d_{\min}(n)\sim\frac{\log n}{100\log 9\,\log\log n}.
$$

**Choosing the local obstructions.** For each pair $c\in\{0,1\}$, $0\le d<D$, choose a distinct prime $p=p_{c,d}\le D^2$, congruent to 3 modulo 4, such that $p\nmid25^D-4^c25^d$. This difference is positive and at most $25^D$, so it excludes at most $D\log 25/\log 2$ distinct primes. Fewer than $2D$ primes have been used at any step. The classical prime number theorem for arithmetic progressions gives $\pi(D^2;4,3)\sim D^2/(4\log D)$, which exceeds both exclusions combined for all large $D$. [Penn State, Chapter 11, *Primes in Arithmetic Progressions — II*, Corollary 21, equation (37)](https://personal.science.psu.edu/rcv4/568s20/568chapter11.pdf)

Set
$$
 n=1+25^D+25^k(x^2+y^2).
$$
For each chosen $p$, impose $n-1-4^c25^d\equiv p\pmod{p^2}$. This asks that $x^2+y^2$ have the residue $25^{-k}(4^c25^d-25^D+p)\pmod{p^2}$, a unit by the choice of $p$. For the set $S$ of squares modulo $p$, both $S$ and $t-S$ have $(p+1)/2$ elements for every residue $t$. Their intersection gives a representation of $t$ as a sum of two squares. At least one coordinate $z$ is nonzero modulo $p$. Changing it to $z+jp$ adjusts its square by $2zjp\pmod{p^2}$, giving the required lift.

Also impose $x\equiv1,\ y\equiv2\pmod4$ and $x\equiv1,\ y\equiv0\pmod5$. All moduli are pairwise coprime, so the Chinese remainder theorem gives a class for each coordinate modulo
$$
 M=20\prod_{c,d}p_{c,d}^2,\qquad
 \log M\le\log20+8D\log D\le\log20+0.08E.
$$

**Size and minimality.** Put $A=3^E/5^k$. Choose $A\le x<A+M$ and $0\le y<M$ in the prescribed classes. Since $k=O(\log E)$, the displayed bound gives $M=o(A)$. Also $25^D=o(9^E)$. Thus $9^E\le n=(1+o(1))9^E<9^{25E}$. For large $k$, $D>k$, and
$$
 (n-1)/25^k=25^{D-k}+x^2+y^2\equiv1\pmod5.
$$
Consequently $v_5(n-1)=2k$. The selector threshold for depth $k$ is $9^E$ and that for depth $k+1$ is $9^{25E}$, so the maximal depth is $k$. The order of 9 modulo $25^k$ is $E$ since its order modulo 5 is 2 and $v_5(81^t-1)=1+v_5(t)$ for $t>0$ by lifting the exponent. Hence $n\equiv1\pmod{25^k}$ makes $b=0$ the unique selected exponent $0\le b<E$. The chosen root $3^b=1$ also certifies primitivity.

The parity classes give $n-1\equiv6\pmod8$. For $c\ge2$, the residual $n-1-4^c25^d$ therefore cannot be a sum of two squares, whose residues modulo 8 omit 6. For $c=0,1$ and $d<D$, the assigned prime divides the residual exactly once. If a prime congruent to 3 modulo 4 divides a sum of two squares, it divides both coordinates, hence its square divides the sum. This excludes every $d<D$. At $d=D$ the defining expression for $n$ supplies $c=0$, $u=5^kx$, $v=5^ky$. Finally, $\log n\sim E\log9$ and $\log\log n\sim\log E$, giving the stated asymptotic. The bound concerns representations with the selected first root fixed throughout.
