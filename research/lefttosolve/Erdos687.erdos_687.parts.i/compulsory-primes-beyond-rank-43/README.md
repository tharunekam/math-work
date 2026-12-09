# Compulsory prime factors of Jacobsthal maximizers at ranks 44–54

Let $j(n)$ be the least length for which every interval contains an integer coprime to $n$, and $H(k)=\max_{\omega(n)=k}j(n)$. For **every** $44\le k\le54$, each maximizing support contains $2,3,5,7,11,13$. At each rank 44 through 46 it also contains $17$. At rank 44 it contains $19$ and $23$, so the product $223{,}092{,}870$ divides every maximizing modulus. These divisibility statements do not assume a numerical value for the unrestricted maximum at any of these ranks. In fact the tests apply whenever $j(n)$ is at least the corresponding primorial lower bound.

| Rank | Verified primorial gap | Compulsory product proved here | Least parity-exclusion margin |
|---:|---:|---:|---:|
| 44 | 616 | 510510 | 8 |
| 45 | 642 | 510510 | 6 |
| 46 | 660 | 510510 | 4 |
| 47 | 686 | 30030 | 6 |
| 48 | 718 | 30030 | 5 |
| 49 | 742 | 30030 | 6 |
| 50 | 762 | 30030 | 6 |
| 51 | 798 | 30030 | 9 |
| 52 | 810 | 30030 | 6 |
| 53 | 834 | 30030 | 4 |
| 54 | 858 | 30030 | 5 |

Write $\Omega(k)$ for the largest number of consecutive sites coverable by $k-1$ odd prime rows. Ziller's Lemma 2.5 gives the exact candidate $2\Omega(k)+2$ for an even maximizing support. The exclusion of odd supports therefore gives $H(k)=2\Omega(k)+2$ throughout this range. Combining this identity with Ziller’s bound $\Omega(44)<320$ gives $H(44)\le640$. Ziller's strict doubling inequality $H(k)<2H(k-1)$ also follows here at every $44\le k\le54$. At 44 use $H(43)=610$ and the bound 640. For $45\le k\le54$, the preceding rank's odd-row obstruction at width $h(k-1)-1$ implies $\Omega(k)\le h(k-1)-2$, giving $H(k)\le 2h(k-1)-2$.

## Finite certificates for arbitrary prime supports

An explicit assignment on the first $k-1$ odd primes covers the half-interval $1,\ldots,m$. Adding 2 and applying CRT covers $2m+1$ consecutive sites, hence gives the gap $2m+2$. We use one residue vector per rank from [Ziller and Morack's public table](https://arxiv.org/src/1611.03310v2/anc/remainders.txt); the attached verifier checks every site, every prime and the entire rank count.

To exclude a support **without 2**, use all $k$ odd rows on $W=2m+1$ consecutive sites. To exclude any later prime $q$, 2 is already compulsory. On the uncovered parity there are at least $m$ consecutive half-indices. Multiplying by the inverse of 2 merely permutes the possible residues of each odd row. Consequently, proving that $k-1$ odd rows omitting $q$ cannot cover $W=m$ sites rules out $q$'s omission from the original support.

For an already compulsory set $F$ of odd primes, its excluded residues are arbitrary. By CRT the surviving half-sites always take the form $S_a=\{1\le j\le W:\gcd(a+j,\prod F)=1\}$, where $a$ runs through **every** residue modulo $\prod F$. For each remaining prime $p<W$, bound its contribution by the maximum size of one residue class on $S_a$. Each $p\ge W$ has capacity 1. With $b$ rows left, sum the $b$ largest capacities, inserting any number of unit placeholders. If this sum is smaller than the current stock, coverage is impossible. Otherwise branch on the next prime's absence, or on each of its class choices with at least two hits. A choice with at most one hit can be replaced by a distinct unused prime larger than $W$ or dropped. This replacement preserves an upper bound for *all* unrestricted supports of at most the stated rank. Applying the same bound to the children removes branches that cannot cover the remaining stock.

The first 48 exclusions used 370,779 states. The next eleven exclusions used 1,433,996 states after reflection. Their 2,864,625 unreflected states and every per-phase count were independently regenerated in reverse residue order. Eight further tests exclude omission of 13 at each rank from 47 through 54, adding 1,886,078 reflected states. At ranks 45 and 46, the tests for 17 use all 7,508 reflection orbits at each rank. The first 69 tests together cover 14,202,457 unreflected states. The rank-44 test for 19 covers 127,628 representatives of the 255,255 phases and uses 4,446,661 unreflected states. This brings the totals to 70 tests and 18,649,118 states. Reflection sends $j$ to $W+1-j$ and the phase $a$ to $-a-W-1$ modulo the product of the forced primes. It permutes the available classes of each candidate prime. Each phase and its mirror therefore have the same complete search-tree size. The [per-orbit counts](reflection-counts.jsonl) list the smaller representatives in increasing order, including the unique fixed phase. The C++ verifier checks every individual phase and can write its node counts for comparison with this list. An independent direct parity calculation enumerated all 16 subsets of $\{3,5,7,11\}$, all induced CRT phases, and every allowed remaining prime's residue occupancy. Across all 176 rank/subset pairs its minima agreed with a second sliding-window implementation. The [per-subset least margins and witnesses](certificates.json) include the empty subset and primes beyond the window. Run `g++ -std=c++17 -O3 verify.cpp -o verify && ./verify < primorial-covers.txt` to regenerate every lower bound and every exclusion.


### Weighted exclusions for three rank-44 phases

When 19 is omitted, the six assigned odd primes have product 255,255. For phase representatives 84,914, 84,915 and 84,916 we use the [integer weight table](rank44-weights.hpp) on the remaining sites in increasing order. Every site weight is between 0 and $D=65,536$. For each unused prime $p<307$ other than 19, let $M_p$ be the maximum weight in a single residue class. The total weight that 37 further rows can cover is at most
$37D+\sum_p \max(0,M_p-D).$
Each chosen larger prime hits at most one remaining site and each smaller prime can contribute its excess at most once. The weights of all remaining sites exceed this bound by 847, 3,419 and 704, respectively. Reflection reverses the site order, and the verifier recomputes both orientations from their actual sites. All other roots use the ordinary exhaustive capacity bounds.

The unrestricted calculations through 43, the even/odd comparison and the rank-44 upper premise are in [Ziller (2019), Lemma 2.5 and section 3](https://arxiv.org/pdf/1903.11973). Wu and Peng report explicit nonprimorial lower bounds strictly exceeding the primorial values at every rank from 44 through 71. Their positive witnesses and our universal exclusions answer different finite questions. Combining the published strict improvement at rank 44 with the parity exclusion gives $618\le H(44)\le640$. [Wu and Peng, 2026, DOI 10.5281/zenodo.24616396](https://doi.org/10.5281/zenodo.24616396). None of the positive divisibility statements requires an exhaustive list of optimal balanced profiles beyond 43.

### The omission of 23 at rank 44

The previously established odd primes through 19 have product 4,849,845. For each interval of 307 sites we considered every joint phase up to reversal. A sliding table of actual residue counts excludes 2,334,095 of the 2,424,923 phases at the root. The remaining 90,828 phases split into 90,659 exhaustive searches and 169 [integer-weighted certificates](rank44-omit23-weights.txt). The same weighted inequality applies with 36 available prime rows. Each of the 169 margins is positive, including the smallest margin of one unit. Altogether the calculation takes 5,281,992 representative states and 10,563,983 states counting both orientations. The [replay](rank44-omit23.cpp) regenerates the root table, every ordinary subtree and every weighted bound. The [result](rank44-omit23-result.json) also binds the SHA-256 of every nontrivial per-phase count. With this extension the package contains 71 exclusions and 29,213,101 unreflected states.
