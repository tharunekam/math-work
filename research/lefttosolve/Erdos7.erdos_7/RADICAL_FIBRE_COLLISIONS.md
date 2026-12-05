# Repeated prime exponents and residue collisions

Let $a_m\bmod m$, for $m$ in a finite set of distinct odd integers greater than one, cover the integers. Put $L=\operatorname{lcm}_m m$, $R=\operatorname{rad}(L)$, and $H=\max_{p\mid L}v_p(L)$. For $t\ge0$, set $D_t=R^t$, $g_t(m)=\gcd(m,D_t)$, and $c_t(m)=m/g_t(m)$.

## A necessary collision at some depth

There exist $t$ with $1\le t<H$ and distinct $m,n$ such that

$$
c_t(m)=c_t(n)>1,\qquad
\gcd(D_t,m,n)\mid a_m-a_n,\qquad
\gcd(m,n)\nmid a_m-a_n .
$$

To see this, restrict the cover to $x=r+D_t y$. Row $m$ is active exactly when $g_t(m)\mid r-a_m$, and then pulls back to a single residue class modulo $c_t(m)$. For two active rows with equal output modulus, the two pulled-back residue classes are identical if $\gcd(m,n)\mid a_m-a_n$. Indeed, the three congruences modulo $D_t,m,n$ are pairwise compatible, so the generalized Chinese remainder theorem gives a common point. Two congruences with the same modulus and a common point are identical. Conversely, compatibility with the fixed fibre already forces $\gcd(D_t,m,n)\mid a_m-a_n$.

Suppose the asserted pair never occurs. Begin at $t=0$ with the given cover. At each chosen fibre, retain one copy of every identical projected row. The preceding criterion makes the remaining nonunit moduli distinct. They are odd. Choose the next base-$R$ digit that misses every row of squarefree modulus. Such a digit exists by the odd squarefree covering theorem, since all of those moduli divide $R$. Restriction to this digit removes every row that would have reached modulus one. All surviving rows still cover the new fibre. The maximal exponent remaining decreases by one at each restriction, so after $H$ steps no row can survive. This contradicts coverage. [Balister, Bollobás, Morris, Sahasrabudhe and Tiba, *The Erdős–Selfridge problem with square-free moduli*](https://arxiv.org/abs/1901.11465)

In particular, two different moduli must share the same maximum prime exponent $h\ge2$ and the same set of primes attaining that maximum. The common positive exponents of $c_t(m)$ give both facts. A family having at most one modulus for each such pair of height and prime set is therefore impossible at every finite rank, independently of the sizes of the exponents.

## A least-period cover

For a hypothetical cover of least positive period, the asserted collision occurs already at $t=1$. More precisely, every $r\bmod R$ missed by the squarefree rows must activate at least one genuine collision. Otherwise the nonunit projected rows in that fibre deduplicate to an odd distinct cover of period dividing $L/R<L$. The same argument applies to a cover of least period among those using at most $k$ primes, since restriction introduces no new prime.

At $t=1$ the two moduli have exactly the same primes of exponent at least two, with the same exponents. Their original congruences are disjoint, while their residues agree modulo the common radical. Write $\mathcal B$ for all unordered pairs satisfying these conditions. For an arbitrary uniform distribution on a finite subset of the fibre residues, the probability of missing every squarefree row is at most the sum over $\mathcal B$ of the probabilities that both rows of the pair are active. Each pair's simultaneous activation can be tested using only its two radicals and the chosen unit digits.

For at most nine odd primes, use the unit-digit box of PERIOD_GEOMETRIC.md. Restriction to the rank alphabets and deletion of one digit per pure prime leave at least a fraction $1-83354989/113541120>1/4$ of that box missed by the squarefree rows. This follows by setting all nine exponent caps to one in the squarefree mass computation. For $k<9$ append unused coordinates as in that argument. A pair in $\mathcal B$ shares a repeated prime and must differ in the presence of an exponent-one prime, so its radical union has at least two prime factors. Fixing their required digits has probability at most $1/[(3-1)(5-1)]=1/8$ in the box; empty pairs have probability zero. At least three genuine equal-core pairs must therefore occur in a least-period cover with this support bound, for arbitrary exponents.

These necessary conditions still allow many different moduli to share a repeated prime-power part with compatible unit digits and incompatible higher digits. They do not decide the unrestricted existence question.

