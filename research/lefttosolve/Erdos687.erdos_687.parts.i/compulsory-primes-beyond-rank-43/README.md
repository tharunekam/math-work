# Compulsory prime factors of Jacobsthal maximizers at ranks 44–54

Let $j(n)$ be the least length for which every interval contains an integer coprime to $n$, and $H(k)=\max_{\omega(n)=k}j(n)$. For **every** $44\le k\le54$, each maximizing support contains $2,3,5,7$. At ranks 44, 45 and 46 it also contains $11$. At rank 44 it contains $13$. These divisibility statements do not assume a numerical value for the unrestricted maximum at any of these ranks. In fact the tests apply whenever $j(n)$ is at least the corresponding primorial lower bound.

| Rank | Verified primorial gap | Compulsory product proved here | Least parity-exclusion margin |
|---:|---:|---:|---:|
| 44 | 616 | 30030 | 8 |
| 45 | 642 | 2310 | 6 |
| 46 | 660 | 2310 | 4 |
| 47 | 686 | 210 | 6 |
| 48 | 718 | 210 | 5 |
| 49 | 742 | 210 | 6 |
| 50 | 762 | 210 | 6 |
| 51 | 798 | 210 | 9 |
| 52 | 810 | 210 | 6 |
| 53 | 834 | 210 | 4 |
| 54 | 858 | 210 | 5 |

Write $\Omega(k)$ for the largest number of consecutive sites coverable by $k-1$ odd prime rows. Ziller's Lemma 2.5 gives the exact candidate $2\Omega(k)+2$ for an even maximizing support. The exclusion of odd supports therefore gives $H(k)=2\Omega(k)+2$ throughout this range. Ziller independently obtained $\Omega(44)<320$, so $H(44)$ is an even integer between 616 and 640 inclusive. Ziller's strict doubling inequality $H(k)<2H(k-1)$ also follows here at every $44\le k\le54$. At 44 use $H(43)=610$ and the bound 640. For $45\le k\le54$, the preceding rank's odd-row obstruction at width $h(k-1)-1$ implies $\Omega(k)\le h(k-1)-2$, giving $H(k)\le 2h(k-1)-2$.

## Finite certificates for arbitrary prime supports

An explicit assignment on the first $k-1$ odd primes covers the half-interval $1,\ldots,m$. Adding 2 and applying CRT covers $2m+1$ consecutive sites, hence gives the gap $2m+2$. We use one residue vector per rank from [Ziller and Morack's public table](https://arxiv.org/src/1611.03310v2/anc/remainders.txt); the attached verifier checks every site, every prime and the entire rank count.

To exclude a support **without 2**, use all $k$ odd rows on $W=2m+1$ consecutive sites. To exclude any later prime $q$, 2 is already compulsory. On the uncovered parity there are at least $m$ consecutive half-indices. Multiplying by the inverse of 2 merely permutes the possible residues of each odd row. Consequently, proving that $k-1$ odd rows omitting $q$ cannot cover $W=m$ sites rules out $q$'s omission from the original support.

For an already compulsory set $F$ of odd primes, its excluded residues are arbitrary. By CRT the surviving half-sites always take the form $S_a=\{1\le j\le W:\gcd(a+j,\prod F)=1\}$, where $a$ runs through **every** residue modulo $\prod F$. For each remaining prime $p<W$, bound its contribution by the maximum size of one residue class on $S_a$. Each $p\ge W$ has capacity 1. With $b$ rows left, sum the $b$ largest capacities, inserting any number of unit placeholders. If this sum is smaller than the current stock, coverage is impossible. Otherwise branch on the next prime's absence, or on each of its class choices with at least two hits. A choice with at most one hit can be replaced by a distinct unused prime larger than $W$ or dropped. This replacement preserves an upper bound for *all* unrestricted supports of at most the stated rank. Applying the same bound to the children removes branches that cannot cover the remaining stock.

The complete searches verified 48 exclusions in 370,779 states. An independent direct parity calculation enumerated all 16 subsets of $\{3,5,7,11\}$, all induced CRT phases, and every allowed remaining prime's residue occupancy. Across all 176 rank/subset pairs its minima agreed with a second sliding-window implementation. The [per-subset least margins and witnesses](certificates.json) include the empty subset and primes beyond the window. Run `g++ -std=c++17 -O3 verify.cpp -o verify && ./verify < primorial-covers.txt` to regenerate every lower bound and every exclusion.

The unrestricted calculations through 43, the even/odd comparison and the rank-44 upper premise are in [Ziller (2019), Lemma 2.5 and section 3](https://arxiv.org/pdf/1903.11973). The unrestricted exact values beyond 43 are separate from the primorial lower vectors. None of the positive divisibility statements requires an exhaustive list of optimal balanced profiles beyond 43.
