# A prescribed transverse line and two layers at a variable distance

Let $U,V$ be the horizontal and vertical recurrence periods from **orthogonal-receipt.json**. For every $K,L\geq 0$ and every positive $d$ coprime to 72,930, infinitely many positive integers $n\equiv1\pmod6$ make $1+n^7 2^k3^\ell$ composite on all the following sets.

- The line $k\equiv K\pmod U$.
- The layers $\ell\equiv L\pmod V$ and $\ell\equiv L+d\pmod V$.
- The grid on which both exponents are multiples of seven.

Use the archived three-line witness at $K=L=0$, with seventh root $n_0$ and full modulus $Q=6H$. Its first, second and transverse lists of divisors certify one-dimensional covers of respective periods 43,560,000, 716,040 and 237,600. Their least common multiple is 86,640,840,000. Its distinct prime factors are 2, 3, 5, 11, 13 and 17. Thus $d$ permutes the residues within each cover. All permitted values of $d$ are odd.

Choose nonnegative $t,w$ divisible by seven such that $t+K\equiv0\pmod U$ and $w+L\equiv0\pmod V$. Both periods are coprime to seven. Prescribe
$$
n\equiv n_0^d 2^{t/7}3^{w/7}\pmod H,\qquad n\equiv1\pmod6 .
$$
The two congruences are compatible because $H$ is coprime to six.

For the first or second layer take $i=0$ or $1$. For any target $k$, some source $x$ satisfies $dx\equiv k+t$ modulo the period of the corresponding covering list. A row for $x$ has a divisor $a>1$ of $1+n_0^7 2^x3^i$. Its tabulated power-of-two period divides that list's period. Its power-of-three period divides $V$. Consequently, when $\ell\equiv L+id\pmod V$,
$$
n^7 2^k3^\ell\equiv(n_0^7 2^x3^i)^d\equiv-1\pmod a .
$$
For the transverse line choose $y$ with $dy\equiv\ell+w\pmod{237600}$. Its row for $(0,y)$ works since $k+t\equiv0\pmod U$. Every sufficiently large positive $n$ in the progression makes each certified divisor proper. On the seventh grid, write the number as $1+z^7$ and factor off $1+z$.

The dilation and two independent translations move the source diagonals. The theorem here covers the three periodic lines and the seventh grid. The restriction on $d$ involves only the six small primes above. For example $d=7,19,23,29,31$ all qualify.

## A prescribed higher power

Let $h$ divide the allowed gap $d$. If $\gcd(h,U)$ divides $K$ and $\gcd(h,V)$ divides $L$, the multiplier can be taken to be a $(7h)$-th power. Choose $t,w$ as before with the stronger condition $7h\mid t,w$. The solvability conditions are exactly the two displayed divisibilities, since $U,V$ are coprime to seven. Prescribe
$
c\equiv n_0^{d/h}2^{t/(7h)}3^{w/(7h)}\pmod H,\qquad c\equiv1\pmod6 .
$
The previous row argument now uses $c^{7h}$ as the multiplier. For each odd prime $q$ dividing $7h$, the expression on $q\mid k$ and $q\mid\ell$ becomes $1+z^q$, with proper divisor $1+z$. These grids all hold for the same $c$.

In particular, taking $d=h=7^j$ works at every pair of positions $K,L$. Taking $d=h$ to be a product of any finite number of odd primes coprime to $72930UV$ gives one simultaneous grid for each such prime, in addition to the seventh grid and all three prescribed lines. The example below takes $K=L=0$, $d=h=133$, and verifies multiplier degree 931 with both the 7- and 19-grids.

## Replay

From this directory run the following command to reproduce the example $K=100,L=938,d=19$.

    node nonadjacent.mjs | diff -u nonadjacent-receipt.json -

The program checks all 435 transformed rows, both modular periods for each divisor, the complete coverage arrays and properness of the divisors. A different example can be requested with this command.

    node nonadjacent.mjs K L d
    node nonadjacent.mjs 0 0 133 133 | diff -u nonadjacent-power-receipt.json -

The source and the arithmetic receipt support partial results on the Erdős 203 worker. The full conjecture remains open.
