# Unreviewed restart observation on deep diagonal involutions

This is a proposed arithmetic explanation for the location of particular distant vertices. It has not received independent review. Its lower bounds do not determine any sphere comparison.

Suppose $n>2$ and $a^2\equiv-1\pmod n$. The projective class $q_a=\mathrm{diag}(a,-a)$ is an involution. Conjugation by it preserves generator lengths, since it fixes $s$ projectively and sends $t$ to $t^{-1}$. Put $D=\mathrm{diag}(1,-1)$ over the integers. For an integral determinant-one word matrix $W$ representing this projective class, choose the sign of $a$ so that $WD\equiv aI\pmod n$. The matrix $B=WD$ has determinant $-1$ and $\det(B-aI)$ is divisible by $n^2$. Hence
$$
 \mathrm{tr}\,B\equiv a-a^{-1}\pmod{n^2}.
$$
The inverse on the right is calculated modulo $n^2$. The residue on the right is independent of the lift of $a$ from modulo $n$, since replacing $a$ by $a+kn$ changes $a-a^{-1}$ by $kn(1+a^{-2})\equiv0\pmod{n^2}$. Changing the sign of $a$ also changes the sign of the residue, preserving its least absolute magnitude $M$.

Let $\alpha=((3+\sqrt{13})/2)^{1/4}$ as in [the cyclic shear estimate](layers.md). If a spelling of $W$ has length $L$, the spectral radius of $WD$ is at most $\alpha^L$. Both $S$- and $T$-type letters occur, since a pure rotation or translation cannot represent $q_a$ for $n>2$. If the spelling already begins with a translation and ends with a rotation, retain it. Otherwise split it as $uv$ so that its cyclic cut falls after a rotation and immediately before a translation. The matrix $uvD$ is conjugate to $vDu=v(DuD)D$. Conjugation by $D$ preserves generator types and $D^2=I$. Thus the spelling $v(DuD)$ begins with a translation and ends with one of the actual rotations already counted in $L$. Pair each maximal translation run with its following rotation and apply the integral shear bound. The final $D$ has Euclidean operator norm one and is never used as a rotation for pairing. The trace of a real determinant-minus-one matrix has absolute value $\rho-\rho^{-1}$, where $\rho$ is its spectral radius. Therefore the proposed distance bound is
$$
 |q_a|_Q\ \ge\ \frac{\operatorname{arsinh}(M/2)}{\log\alpha}.
$$

The retained distance tables identify these projective matrices as the unique farthest points at the three listed levels. The entries in the lower-bound column follow directly from the congruence formula. At $L=8$, $\alpha^8-\alpha^{-8}=3\sqrt{13}<11$. Also $\alpha<1349/1000$ and $(1349/1000)^{30}<8000$, enough for both larger levels.

| $n$ | $a$ | $M$ | Distance lower bound | Measured distance | Measured quotient peak |
|---:|---:|---:|---:|---:|---:|
| 5 | 2 | 11 | 9 | 9 | 4–6 |
| 193 | 81 | 10,198 | 31 | 42 | 28 |
| 194 | 75 | 8,104 | 31 | 40 | 28 |

Here is an explicit family where $M$ is comparable with $n^2$. Take $m>0$ a multiple of $50$, $r=m^2+1$, and $n=5r$. Choose $a\equiv m\bmod r$ and $a\equiv2\bmod5$. Then $a^2\equiv-1\bmod n$. Modulo $r^2$, the inverse of $m$ is $-m(1+r)$, so $a-a^{-1}\equiv u=m(r+2)$. Modulo 25 the same expression is $2-13\equiv14$. Since $r\equiv1\pmod{25}$ and $u\equiv0\pmod{25}$, the solution modulo $n^2=25r^2$ is $14r^2+u$, giving $M=11r^2-u$. In particular these diagonal points have distance at least $2\log_\alpha n-O(1)$. The argument gives neither their position relative to the peak in this infinite family nor a second increase in the sphere sizes.
