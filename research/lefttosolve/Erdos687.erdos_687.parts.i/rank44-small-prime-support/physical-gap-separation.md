# Exact separation of maximal gaps on the integer line

Let $N$ have 44 distinct prime factors, with exactly four at least 307, and suppose its reduced residues have a gap of width 616. For each lower rank in the table, take any modulus $m$ with that many distinct prime factors which attains the global maximum $H(k)$. Consider the closed interval between consecutive units giving a maximum gap for $m$ and a width-616 gap for $N$. Both intervals now have their **actual integer positions** for the ordinary divisibility tests by $m$ and $N$.

The two intervals are disjoint. The table gives the exact least possible distance between their closest endpoints. Each minimum is attained for every choice of the four large primes of $N$, allowing $m$ and the positions of both gaps to vary. Prime powers have no effect. The number in the last column refers to the common fixed primes in one attaining catalogue comparison.

| Old rank | Least distance between the closed intervals | Shared fixed primes in witness |
|---:|---:|---:|
| 24 | 1275855784425482666551483344678 | 22 |
| 27 | 2687319595452600841511689819865628 | 24 |
| 30 | 14796114855551375858292479082185824404 | 26 |
| 33 | 11949075643616401961733635478148218504000546960 | 30 |
| 34 | 239561777498033720594704140087597278163213805698096 | 32 |
| 35 | 152772916982181320184168211777035040119654868016 | 31 |
| 36 | 29388448967119465527936253670851142937337848885478922 | 33 |
| 37 | 1967618177008350034897848875192315923314967961332166358 | 34 |
| 38 | 92099419045515328080019172988905923719553720865436 | 32 |
| 39 | 308892189469214810691699423123352516040181958699370 | 33 |
| 40 | 51380420457586459344650851572313346697299709353338710594620 | 36 |
| 41 | 1178999810302030186387866775683548720723522532864575434254 | 35 |
| 42 | 762866937970923660782663562708358323779679317626983179624 | 35 |
| 43 | 2166002566927180182797423516357470541233819644726853653739136390 | 38 |

For comparison, the separately verified edit-distance table in `nested-gap-edits.md` permits moving the residue classes to line up the two windows. Here all shared primes cover their ordinary multiples throughout the number line. This gives the much larger coordinate separation.

## Proof of necessity and attainment

Write the old interval as $[a,a+g]$ and the new interval as $[b,b+616]$. In a lower-rank catalogue entry, the fixed primes specify $a\equiv s_p\pmod p$. For each new small prime, the explicit family specifies the covered offset $r_p$ in the new window, so $b\equiv-r_p\pmod p$, with $r_p$ replaced by $616-r_p$ in the reflected orientation. Therefore $d=b-a$ obeys

$$d\equiv-r_p-s_p\pmod p$$

at each common fixed prime. Their product $P$ gives one congruence class $v\pmod P$. The check computes its representative $0\le v<P$ and verifies $v>g$ and $v-P<-616$ in every case. Hence no pair of closed intervals intersects. With the new interval on the right, its least possible distance for that comparison is at least $v-g$. Reflecting the full integer line takes a left occurrence to a right occurrence with identical endpoint distance. It preserves genuine divisibility and both lists of orientations.

To realize $d=v$, fix the four specified large primes in any chosen bijection with the four new repair sites. Choose the old repair primes, if necessary, to be pairwise distinct primes larger than every prime in the new modulus and the old fixed support. Assign one to each of the at most three old residual sites. The old and new systems prescribe congruences on $a$ and $a+d$. On shared primes they agree by the calculation of $v$. Every other prime is present in just one system. The Chinese remainder theorem constructs an integer $a$, and adding a common multiple gives positive starts. The two physical windows then have the required coprimality patterns. Minimizing $v-g$ over the finite lists proves the table; the proof works for any four large primes.

These fourteen conclusions apply to all but a proportion $O(1/\log\log X)$ of the rank-44 moduli $N\le X$ having a coprime gap of width at least 616. The classification in this directory shows that at most four prime divisors are at least 307. Those with precisely four have a positive leading term of order $X(\log\log X)^3/\log X$. The remaining moduli have at most three such primes, so their count is $O(X(\log\log X)^2/\log X)$ by the same finite-support count. This asymptotic orders moduli by size. The extremizing interval positions may be far beyond $N$.

## Frequency at the exact rank-43 separation

There is one radical $M$ giving the old rank-43 maximum. For any specified new radical $N$ in this family, let $G=\gcd(M,N)$. Its value is 15695870220016261622585680847036619757153548815071888159625442510. The five primes of $M$ outside $N$ are $131,151,157,173,199$, so $M/G=106917076459$. The four possible residues of $d=b-a$ are distinct.

| Old orientation in the catalogue | New orientation | Least nonnegative residue modulo $G$ |
|---:|---|---:|
| 0 | Forward | 2166002566927180182797423516357470541233819644726853653739137000 |
| 0 | Reflected | 7680848909198828848852822098784161882820466003877724516472731632 |
| 1 | Forward | 8015021310817432773732858748252457874333082811194163643152710872 |
| 1 | Reflected | 13529867653089081439788257330679149215919729170345034505886305504 |

For a fixed integer delay $d$, there are exactly 24 pairs of maximum-gap starts $(a,a+d)$ in one period of length $\operatorname{lcm}(M,N)$ if $d$ is in the table, and zero pairs otherwise. One row of the table fixes both orientations. Every permutation of the four large-prime repairs then gives exactly one simultaneous CRT solution modulo the least common multiple. The 24 solutions are distinct modulo $N$.

At the nearest possible endpoint distance, the first row realizes an old gap on the left, and its reflection in the last row realizes an old gap on the right. Their new orientations differ. Hence 48 distinct new starts are involved among the $48(M/G)$ new maximum-gap starts in that common period. For any fixed choice of the four large primes, exactly **one in 106,917,076,459** of its maximum-gap starts has an old rank-43 maximum at this sharp distance. The signed difference residues, the five-prime product, and this multiplicity were independently checked.

## Direct verification

Run `node physical-gap-separation.mjs`, optionally passing a local copy of the original `physical-starts.json`. The program authenticates the original catalogue as Git blob `d44cfcbffc5e2fd41105da273f0536e35b4c4b82` and solves each system using integer arithmetic. For each of the fourteen minima, it also reconstructs two concrete positive starting integers with new large primes $307,311,313,317$. It tests every integer in both intervals for divisibility by all the relevant prime factors, including both endpoints. The archived JSON gives these starts, complete moduli as prime lists, common CRT period and the relevant lower-rank catalogue entry.

- [Catalogue of all lower-rank maximizing phases](https://github.com/tharunekam/math-work/tree/9adbf4bfece3990cd1b3464dcc2078ed9df430db/research/lefttosolve/Erdos687.erdos_687.parts.i/rank-maximizer-census)
- [Rank-44 maximum-support family and its two possible core orientations](https://github.com/tharunekam/math-work/tree/345230b7d7456816f5ff5d3072e992ea46874c4a/research/lefttosolve/Erdos687.erdos_687.parts.i/rank44-small-prime-support)
