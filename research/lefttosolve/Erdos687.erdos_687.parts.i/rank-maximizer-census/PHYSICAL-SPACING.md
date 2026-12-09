# Separation of extremal physical intervals

Among the fourteen ranks 24, 27, 30, and 33 through 43, two distinct positive integer starts of maximum Jacobsthal gaps are at least **39,612,879,003,893,821,554,288,360** apart. The distance between the two closed intervals, measured from the right endpoint of the earlier interval to the left endpoint of the later one, is at least **39,612,879,003,893,821,554,288,124**. Both bounds are attained by the same pair.

| Rank | Left endpoint | Gap | Squarefree modulus |
| ---: | ---: | ---: | ---: |
| 24 | 6387227083746398972439727112182655960627 | 236 | 715108026234373226878438343417219130 |
| 27 | 6387227083746438585318731006004210248987 | 284 | 7195491661389398233461167245730546512713690 |

All factors of these two moduli are at most 3299. Trial division and a direct gcd check on every integer of each interval verify the example. Its joint start conditions repeat with period 32622336796573408631659385701950665533590. The universal lower bound uses the [fourteen-rank location classification](PHYSICAL-STARTS.md), based on Ziller’s complete balanced lists at those ranks.

**Exact difference classes.** Let the first start satisfy the congruences $a\equiv r_p\pmod p$ for $p\in S$, and the second satisfy $b\equiv s_p\pmod p$ for $p\in T$. The integers $h=b-a$ that occur are precisely the solutions of
$$
h\equiv s_p-r_p\pmod p\quad(p\in S\cap T).
$$
Necessity follows by subtraction. For sufficiency, impose on $a$ the first system together with $a\equiv s_p-h\pmod p$ for the second. The shared conditions agree. CRT then gives infinitely many positive starts with $b=a+h>0$. Thus every ordered pair of systems supplies a progression of exact allowable shifts. Its smallest strictly positive member is the least nonnegative residue when that residue is nonzero and the full common period otherwise.

The computation compares all $102^2=10{,}404$ ordered pairs, including a system paired with itself. For the interval separation it subtracts the first gap length from the smallest strictly positive start separation of each pair. When both systems have free sites, it also adds the smallest free offset of the second system and subtracts the largest free offset of the first. The least distance between free sites belonging to two different attaining intervals is **39,612,879,003,893,821,554,288,432**. The example above realizes it at offsets 120 and 192. Here the free sites refer to the positions left uncovered by the fixed primes in a retained system, before choosing individual prime factors for those positions.

[The exact table](physical-spacing.json) gives a minimizing positive pair for the aggregate bounds and for each rank separately. The verifier derives the difference classes in two ways. It first solves conditions on the shared primes and verifies each witness against both original systems. Independently it solves every start system in isolation, subtracts the resulting endpoints and takes the gcd of their periods. Run `node physical_spacing.mjs` for both computations and the direct gcd check.

**Joint fluctuations at multiple starts.** Fix finitely many distinct integer shifts $h_j$ with specified ranks from the table and restrict to a positive-density periodic membership class where all $a+h_j$ are admitted. The [multiplicity limit theorem](MULTIPLICITIES.md) holds jointly on this class. For the positive-degree coordinates, the centered and scaled multiplicities converge to independent Gaussians with their previously computed individual variances. Degree-zero coordinates are constant on the class.

Indeed the separation bound makes the physical intervals around the different starts disjoint. Every prime-factor count contributing to the leading fluctuation at one start therefore has an integer argument different from all those at every other start. Apply the fixed-shift multivariate Erdős–Kac theorem on each constituent progression to the union of all the required offsets. In the limiting independent Gaussian vector, the leading linear forms for distinct starts use disjoint coordinates. The finite mixture over progressions inside the fixed membership class has that same product law. These conclusions concern fixed shifts; the conditional variances and centering remain those of the specified membership class.

## Largest spacing and the two common return distances

Order *all* positive physical starts across the fourteen ranks. The largest distance between consecutive starts is **5,916,654,138,099,491,685,300,955,242,690**. Rank 24 alone has period $P=6080178434649003314926397111010$ and exactly two starts per period. Its successive spacings alternate between
$$
s=163524296549511629625441868320,\qquad
g=5916654138099491685300955242690.
$$
Inserting the remaining ranks can only subdivide these intervals. The rank-24 interval of length $g$ from 3121851365599257472275919489547 to 9038505503698749157576874732237 occurs before the first positive start at every higher rank. It therefore attains the upper bound. The least positive separation proved above also occurs between consecutive starts.

The same two lengths account for **more than 99.8383%** of all consecutive spacings, counted over one common period. To see this, let $E=P\sum_{k>24}\delta_k$, where the sum uses the thirteen other start densities. The start sets at different ranks are disjoint. In each rank-24 period there are on average $E=0.0016182372710185\ldots$ additional starts, so at most that many of the original two spacings are lost. The number of spacings per period increases from two to $2+E$. Hence the proportion having length $s$ or $g$ is at least $(2-E)/(2+E)$.

One can also locate the added starts on either side of the second rank-24 phase. The expected numbers in the shorter and longer open intervals, averaging over their translates by $P$, are respectively $0.0000411596033670\ldots$ and $0.0015770776676515\ldots$. For a congruence system $u\bmod m$, a rank-24 start $a\bmod P$ and a gap length $j$, put $d=\gcd(P,m)$. The contribution of that system to the mean on the open interval is
$$
\frac{d}{m}\#\{h:0<h<j,\ h\equiv u-a\pmod d\}.
$$
For each such $h$, the index of the period translate lies in exactly one residue class modulo $m/d$. Within each higher rank apply inclusion–exclusion over compatible systems. There are 142 nonempty signed intersections across the thirteen ranks. [The data](physical-spacing.json) give both means as exact fractions; the verifier checks that the signed density at each rank equals its independently archived density and that the two means sum to $E$. In particular, considered separately, at least 49.9575% of all spacings have length $s$ and at least 49.8807% have length $g$.
