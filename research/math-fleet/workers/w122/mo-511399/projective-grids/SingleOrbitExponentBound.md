# A finite exponent sieve from one generalized Pell equation

For prescribed positive linear factors $1+a_i x=s_i u_i^2$, choose any two of the three pair fields. Their squarefree radicands are $d_{ij}=\operatorname{sf}(a_i a_j s_i s_j)$. A split pair is handled by finite divisor enumeration. Otherwise the three fields are distinct, because the square class of the product of any two radicands is the third. The algorithm uses exact representatives in the first field and a size bound in the second.

## A bound independent of the second unit computation

Let $\epsilon_j$ be the least positive integral norm-one unit greater than one in the selected fields. Write $Z_j=S_j\epsilon_j^{n_j}$ for the two positive generalized-Pell solutions. Here $0\le n_j$ and $k_j\le S_j<k_j\epsilon_j$ with $k_j$ the absolute difference of its linear coefficients. As proved in CompleteThreeFibers.md and NineUnrestrictedFibers.md, ordering the two noncommon coefficients as $b<c$ gives a strictly positive linear form with
\[
0<\frac{cZ_1}{bZ_2}-1<\min(4N\epsilon_1^{-n_1},N\epsilon_2^{-n_2}),
\qquad N=2a(c-b)+b|c-a|.
\]
The degree-four Matveev estimate in CompleteThreeFibers.md gives
\[
\max(n_1,n_2)<B=(10^{18}L^3)^2,\qquad L=256(T+1),
\]
whenever $T$ bounds the binary lengths of all quantities used to bound the algebraic heights there. The order chosen for the displayed comparison bounds both exponents, so either selected field may be the one actually enumerated.

Take $D=\max(d_1,d_2)$ and let $t$ be the largest binary length of an input coefficient. The implementation uses
\[
T=32(D+2)(\operatorname{bitlength}(D)+8)+8t+256.
\]
Indeed, the ordinary continued fraction of $\sqrt d$ has at most $(\lfloor\sqrt d\rfloor+1)(2\lfloor\sqrt d\rfloor+1)\le8d$ complete-quotient states in its period: its numerator shift lies between $0$ and $\lfloor\sqrt d\rfloor$, and its positive denominator is at most $2\lfloor\sqrt d\rfloor+1$. At most two periods give the fundamental norm-one unit. Each partial quotient is at most $2\lfloor\sqrt d\rfloor+1$. Bounding the convergent numerators and denominators by the product of one plus the partial quotients bounds the unit bit length by the first term of $T$ with room for the factor $2$ in $\epsilon=P+Q\sqrt d$. The representatives have size below $k_j\epsilon_j$. The remaining quantities are coefficient differences, their squares, and $N$, all covered by the added $8t+256$. This establishes the finite exponent bound without constructing the second fundamental unit.

## Congruences on the first exponent

For the selected pair $a,b$, let $H_n+V_n\sqrt d=(u+v\sqrt d)\epsilon^n$, where $(u,v)$ ranges over all exact positive orbit representatives. A valid input has $H_n=2abx+a+b$. At each odd prime $p$ used, the verifier checks either $H_n\equiv a+b\pmod p$ when $p\mid 2ab$, or the three necessary quadratic-residue conditions on $x=(H_n-a-b)/(2ab)\pmod p$. Primes dividing a prescribed multiplier are omitted. Zero is included among the square residues.

For $p\nmid d$, the norm-one unit has order dividing $p-(d/p)$ in the split product or quadratic finite field. For $p\mid d$, its residue has order dividing $2p$ since its scalar coefficient is $\pm1$ and the radical is nilpotent modulo $p$. The verifier reduces these known multiples by exact modular powers. Each condition is periodic in $n$ modulo this computed order.

At stage $j$ set $M_j=\operatorname{lcm}(1,\dots,j)$. When $j$ is a prime power, enumerate every lift of each remaining exponent class from the preceding modulus. Discard representatives at or above $B$. A prime condition is applied as soon as its order divides $M_j$, which occurs at the largest prime-power divisor of that order. Induction preserves every actual nonnegative exponent below $B$. If $M_j\ge B$, each remaining representative is a single integer. Further primes can discard a large exact representative even when their periods do not divide $M_j$. Small survivors are evaluated by exact integral Pell multiplication and their three original conditions are checked. A surviving large representative or an insufficient modulus aborts the certificate.

For the 101 high-period three-mark projections in retained-mark-completions.mjs, primes through 65,000 and stages through 439 suffice. The 1,871 complete norm orbits required 4,826,124 periodic residue tests. No orbit retained more than twelve exponent classes after a stage. Each of the 101 projections admits its original coefficient only.
