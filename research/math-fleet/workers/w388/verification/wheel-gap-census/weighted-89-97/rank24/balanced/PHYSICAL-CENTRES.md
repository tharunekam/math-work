# The physical locations of all gaps of length 236 at rank 24

Set $R=6080178434649003314926397111010$ and $c=3121851365599257472275919489665$. A positive integer $m$ is the midpoint of a gap of size 236 for at least one modulus having 24 different prime factors if and only if
$$m\equiv c\quad\hbox{or}\quad m\equiv -c\pmod R.$$
For each such $m$, the number of distinct squarefree moduli supporting that same gap is exactly
$$\omega(m-2)\,\omega(m+2).$$
For every other $m$ the number is zero.

The two reflected core profiles give this sharp congruence filter. If $r_l$ is a half-index residue of the fixed profile at an odd prime $l\mid R$, a left endpoint satisfies $a\equiv-2r_l\bmod l$. Its midpoint $m=a+118$ satisfies $m\equiv118-2r_l\bmod l$, and $m$ is odd. The CRT solution for the direct profile is $c$. Under reflection the odd residues are $118-r_l\bmod l$, so the midpoint is $-c\bmod R$. The two CRT residues are distinct. Their least positive representatives are both greater than 3.

For either phase, the only integers relatively prime to the core in the closed interval $[m-118,m+118]$ are $m-118,m-2,m+2,m+118$. The two inner sites can and must be covered by distinct new primes. Each of $m-2$ and $m+2$ is coprime to $R$ and exceeds 1. They are coprime to each other since their difference is 4 and they are odd. Consequently, a prime $p\mid m-2$ and a prime $q\mid m+2$ give two admissible distinct primes. Neither can divide an endpoint, since each of the possible differences, 116 and 120, has only prime factors dividing $R$. This gives the required gap modulo $Rpq$. Conversely every rank-24 maximizing modulus has precisely two prime factors outside its fixed core; both must cover the two exposed sites. Distinct choices of $p,q$ give distinct squarefree moduli since the two prime divisor sets are disjoint. The full support and phase theorem supplies the converse for all possible moduli. [Complete classification](EXACT-SUPPORTS-AND-PHASES.md)

The least positive midpoint is $R-c=2958327069049745842650477621345$. Its endpoints are 2958327069049745842650477621227 and 2958327069049745842650477621463. The integers 499 and 647 are primes dividing $m-2$ and $m+2$ respectively. Hence the modulus
$$ 1963003848161734667233932086480911530=R\cdot499\cdot647 $$
realizes the earliest gap. A direct gcd sweep of all 237 sites for this modulus returned exactly the two endpoints. Across the natural numbers, the set of possible centers therefore has ordinary density $2/R$.

The accompanying Lean source encodes both core gcd tables, Euclidean invariance under arbitrary congruent translations, the earliest modulus's factorization, and its complete 237-site gcd table. These declarations certify the physical wheel and interval facts when the standalone pinned compiler accepts them. The unrestricted support theorem and its finite enumeration have separate evidence. [Pinned 4.33.1 kernel run](https://github.com/tharunekam/math-work/actions/runs/47974639055)
