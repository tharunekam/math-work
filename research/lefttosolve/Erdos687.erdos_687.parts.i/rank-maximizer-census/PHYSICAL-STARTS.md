# Physical starts of maximum Jacobsthal gaps

For each of the fourteen ranks in the [support classification](README.md), there is an exactly periodic set of positive integers which occur as the left endpoint of a maximum gap for **some** modulus with that many distinct prime factors. Across all fourteen ranks the 12,186 normalized residue phases reduce to 102 systems of congruences on that endpoint. The least period, first positive start, exact natural density and complete congruence systems for each rank are in [physical-starts.json](physical-starts.json).

## A covering number for arbitrary finite offsets

Fix a finite set of distinct integer offsets $T$. Write $D$ for the set of primes dividing a nonzero difference between two offsets. For an integer $a$ for which each $a+t$ is greater than one, write $c_T(a)$ for the least cardinality of a set of primes containing a divisor of every $a+t$. Then
$$
c_T(a)=\min_{B\subseteq D}\bigl(|B|+|\{t\in T:\text{ no }p\in B\text{ divides }a+t\}|\bigr).
$$
Indeed, intersect an optimal set of primes with $D$ to obtain $B$. Each remaining prime covers at most one missed position. Conversely, start with any $B$ and add a prime divisor of each remaining positive integer. Repeated choices can be shared. This proves the identity. It follows that $c_T(a)$ is periodic on this domain with a period dividing $\prod_{p\in D}p$. For an empty or singleton set of offsets the empty product is one.

Apply the identity to the interior of an interval of length $H(k)$, the largest attainable unit spacing among moduli having exactly $k$ distinct prime divisors. If a selection of at most $k$ primes covers the interior, choose additional distinct primes to reach exactly $k$ if necessary. A covered endpoint would extend the run of nonunits past the rank-$k$ global maximum. Therefore both endpoints are units. Also $H(k)>H(k-1)$: from a longest run at rank $k-1$, add a new prime assigned by CRT to the next position. The covering number of a rank-$k$ maximum interior is consequently exactly $k$.

## Why projection preserves every physical start

In the half-index notation of the [phase search](README.md), a normalized state with $d$ free rows has odd primes $p$ with prescribed classes $r_p$ and $d$ singleton positions $i$. Its fixed congruences for the physical left endpoint are $a\equiv1\pmod 2$ and $a\equiv-2r_p\pmod p$. A start realized by the full state satisfies these congruences.

Conversely, take any positive $a$ satisfying them. Each remaining site $a+2i$ exceeds one and is coprime to all the fixed primes. For any two remaining positions, every prime divisor of their difference belongs to the fixed prime set. Otherwise that prime would repair both sites on an appropriate CRT translate. With one fresh prime for each other hole, this would cover the full interval with $k-1$ rows. Thus the actual missed integers at $a$ are pairwise coprime. Choosing a prime divisor of each gives $d$ distinct fresh labels and a maximizing rank-$k$ radical. These labels may include smaller primes if the concrete positions have such divisors. The classification counts the union over all rank-$k$ moduli. When $d=0$ the fixed primes themselves give the modulus.

The projection is exact for every positive start, including the first. It requires no averaging estimate for the sizes of prime factors. The complete list of fixed congruences is obtained by projecting the normalized states, discarding duplicates and removing any system whose solutions are contained in those of another system. The verifier checks each projected original state contains the conditions of a retained system and every retained system comes from an original state.

## Exact periods, densities and first starts

Let $P$ be the product of all primes appearing in a retained congruence system for the rank. The represented set has period $P$. For each $p\mid P$ the data give two complete residue vectors agreeing at every prime except $p$. One satisfies a system and the other satisfies none. By CRT the resulting starts differ by a multiple of $P/p$. This rules out $P/p$ as a period. The least period divides $P$, so these witnesses prove that it equals $P$.

The density of a system is the reciprocal product of its primes. We computed the density of the union by inclusion–exclusion within groups which agree on their common mandatory primes. A second calculation recursively conditions on each prime and weights each residue by $1/p$. All fourteen rational numbers agreed. The least positive representative of each system is computed by CRT, and the minimum is the first start for the rank. These are physical endpoints of intervals in the ordinary integers; shifting by $H(k)/2$ gives the first center.

| Rank | Gap | Congruence systems | First positive start |
| ---: | ---: | ---: | ---: |
| 24 | 236 | 2 | 2958327069049745842650477621227 |
| 27 | 284 | 12 | 32830417964350146298994940619397 |
| 30 | 332 | 2 | 2163209286331171852715841748753053964601 |
| 33 | 390 | 4 | 658857264549792500636988874479629804151672551221 |
| 34 | 420 | 2 | 11125367223896347016393312129321726895461372084742533 |
| 35 | 438 | 8 | 117690836193414647362735283008092677606311533685554985229 |
| 36 | 462 | 2 | 20533208003936689482296854147976771562393010338513753092161 |
| 37 | 482 | 2 | 530003979415329819519690107830486783655924342091830585411 |
| 38 | 500 | 2 | 4803998044599518996322949985636291470942287184214956394426783717 |
| 39 | 520 | 54 | 934302055740892666870138554305321920579806999341790355262411137 |
| 40 | 544 | 2 | 3300251181506214294061569747846020711429762205784007852195944507 |
| 41 | 566 | 4 | 15610152141856177525442283933420268471218273174781693844730086800476443 |
| 42 | 588 | 4 | 1919001445932107861105957330549140523753916984364091938502676425411601031 |
| 43 | 610 | 2 | 84419989154651374591226707880455708908264845813204416715136102992601675601 |

Run `python3 physical_starts.py` to re-enumerate all normalized phases, check their projections and compute every density, least period and first start from the fixed congruences. The balanced-input completeness premise is the published Ziller enumeration cited in the [rank classification](README.md).

[Exact multiplicity, Gaussian fluctuations and first realizing squarefree moduli](MULTIPLICITIES.md)
