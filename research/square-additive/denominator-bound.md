# Denominators in a rational row of a square-additive grid

Let $b_0<b_1<b_2$ be integer column labels and put $D_i=b_i-b_0$. Suppose a rational row offset $t$ makes the three sums squares. Write their nonnegative square roots as $u/q,v_1/q,v_2/q$ in lowest terms. The denominators coincide because adding an integer to $(u/q)^2$ preserves its reduced denominator $q^2$. The offset $t$ may be negative.

## A bound for every odd prime-power factor

If $P=p^k$ divides $q$ and $p$ is an odd prime, write $q=Ph$. Then
$$P^2\le (b_2-b_0)h^2.$$
In particular, an odd prime-power denominator satisfies $q^2\le b_2-b_0$. For five columns we may take the shortest span among all triples.

For each $i$ the two positive integers $r_i=v_i-u$, $s_i=v_i+u$ satisfy
$$r_i s_i=P^2D_i h^2,\qquad s_i-r_i=2u.$$
For $k>0$ the prime $p$ cannot divide both factors, since it is coprime to their difference $2u$. Thus one factor is divisible by $P^2$. For $k=0$ the bound holds directly. Suppose $P^2>D_2 h^2$. If the smaller factor were a multiple of $P^2$, the larger factor would be at most $D_i h^2$. Hence $s_i$ is divisible by $P^2$ and $0<r_i\le D_i h^2<P^2$. The two smaller factors are both congruent to $-2u$ modulo $P^2$, so they coincide. The larger factors then coincide as well. This makes the products equal although $D_1<D_2$.

## Finite elimination for a fixed cofactor

Put $Q=P^2$. For each gap pick the factor $e_i$ opposite the factor divisible by $Q$, and let $d_i=D_i h^2/e_i$. Then $e_i$ is a positive divisor of $D_i h^2$ and
$$2u=|Qd_1-e_1|=|Qd_2-e_2|.$$
Consequently either $Q(d_1-d_2)=e_1-e_2$ or $Q(d_1+d_2)=e_1+e_2$. In the first case $d_1=d_2$ would give $e_1=e_2$ and then $D_1=D_2$. In the second case the denominator is positive. For fixed $h$ these finite divisor lists determine all possible $Q$, with no prior upper bound on $p$ or $k$. Each candidate still needs the square and coprimality tests on the retained columns.

For even denominator $q=2Q_0$, the roots $u,v_i$ are odd. The factors $(v_i-u)/2,(v_i+u)/2$ have difference $u$ and product $D_i Q_0^2$. If $Q_0$ is an odd prime power, coprimality of $u$ makes one factor coprime to its prime. If $Q_0$ is a power of two, the two factors have opposite parity. In either case the same elimination applies to $Q_0^2$, with $u$ in place of $2u$.

## Application to the five-by-five problem

These restrictions apply to extending fixed integer columns by a rational row. A computational exclusion for a collection of such columns concerns that collection and the stated denominator classes. A positive witness suffices for the original problem when five distinct rows and five distinct columns give all 25 squares after clearing denominators and translating to natural numbers.

The numerical seeds are the published tables collected by Thomas Egense. [Tables and prior searches](https://www.thomas-egense.dk/math/constructing_magic_squares_of_squares_from_mols.html) · [Original problem](https://math.stackexchange.com/questions/3099983/5-times-5-square-additive-set)
