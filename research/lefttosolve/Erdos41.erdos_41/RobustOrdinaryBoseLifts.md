# Robust maximal ordinary integer lifts in two periods

For every sufficiently large prime power $q$, let $N=q^3-1$ and let $A\subseteq\mathbb Z/N$ be a cubic Bose–Chowla block. There exists a choice $C\subseteq[0,2N)\cap\mathbb Z$ of one lift of every element of $A$ such that every $y$ whose residue is outside $A$ in this interval has at least $c q$ exact representations
$$y=u_1+u_2+u_3-v_1-v_2,$$
where all five old vertices belong to $C$, are pairwise distinct, and the sets of five old vertices of these representations are pairwise disjoint for fixed $y$. The constant $c>0$ is absolute. Thus these are actual ordinary six-distinct-entry obstructions, uniformly through the entire interval of length $2(q^3-1)$.

The $q$ still-available candidates in this interval are exactly the other lifts of the $q$ Bose residues. Each can be added separately, and no two of them can be added together to an ordinary $B_3$ set. In particular choosing any one gives a maximal ordinary $B_3$ set of $q+1$ points in the displayed interval. The construction concerns finite interval maximality.

## Independent carries on disjoint witnesses

For each residue $a\in A$ write $e_a\in[0,N)$ for its canonical representative. Set $X_a=e_a+N\xi_a$, with independent unbiased bits $\xi_a$. Any such choice is an ordinary $B_3$ set: an equality of ordinary triple sums gives an equality modulo $N$, and the latter identifies its unordered residue triples.

Fix an external residue $x$ and choose $m\ge q/40-O(\sqrt q)$ modular witnesses with pairwise disjoint five-vertex supports from RobustBoseMaximality.md (round $m$ down uniformly in $x$). In one witness the canonical value $S=e_{u_1}+e_{u_2}+e_{u_3}-e_{v_1}-e_{v_2}$ can be written $x_0+j_0N$ for $x_0\in[0,N)$ and $-2\le j_0\le2$, since $-2N<S<3N$. A prescribed target $y=x_0+jN$, $j\in\{0,1\}$, requires the sum of three positive bits minus two negative bits to equal $j-j_0\in[-2,3]$. Every integer in this six-element interval is obtainable. Thus the success probability of this modular witness for the prescribed *ordinary* target is at least $1/32$. The $m$ witnesses for this target depend on disjoint sets of independent bits.

If $Z_y$ counts successes, the elementary exponential-moment estimate is
$$\mathbb E,2^{-Z_y}\le(1-1/64)^m\le e^{-m/64}.$$
It follows by Markov that $\Pr\{Z_y<m/128\}\le \exp[-(2-\log 2)m/128]$. Summing over fewer than $2q^3$ target integers proves the simultaneous assertion for all sufficiently large $q$. One may, for example, take $c=1/6000$ for sufficiently large $q$, since $\liminf m/q\ge1/40$.

The bit selection can also be made deterministic. Store one of the proved modular matchings for each external residue and use both target sheets. The conditional expectation of $\sum_y2^{-Z_y}$ is the sum, over targets, of products over their disjoint five-entry witnesses. With some bits fixed, each product factor is computed by enumerating at most 32 completions. At each bit choose whichever value has smaller conditional expectation. When $2q^3 e^{-m/64}<2^{-m/128}$, the completed assignment guarantees $Z_y\ge m/128$ for every target. All sets and choices are finite; exhaustive search for the matchings, or the greedy modular construction in the preceding note, provides the starting data.

## All completions after arbitrary deletions

Suppose $d<m/128$ vertices are deleted from $C$. Every external integer is still forbidden because deletion of one vertex destroys at most one witness in each disjoint family. Let $V$ contain both sheet representatives of every Bose residue. An ordinary subset of $V$ is $B_3$ if and only if at most one Bose residue occurs twice. Indeed two doubled residues repeat the positive difference $N$, yielding a nontrivial two-sum equality, which can be padded to a triple equality. Conversely any ordinary equality projects to two identical Bose residue multisets. When there is at most one doubled residue, equality in the integers forces the same number of upper representatives in that fiber, identifying every original entry with multiplicity.

Thus all maximal ordinary completions of the surviving row in $[0,2N)$ have one representative of every Bose residue and a second representative in exactly one fiber. Their number is $q$ for $d=0$ and $(q-d)2^d+d2^{d-1}$ for $d\ge1$, according as the doubled residue was retained or deleted. All have size $q+1$.

For the weaker condition excluding only equal sums of disjoint triples of distinct entries, the entirety of $V$ satisfies that condition. A disjoint equality would have identical residue multisets; because each fiber has only two elements, it would have exactly three distinct doubled residues, each contributing either $N$ or $-N$ to the difference. An odd sum of these cannot be zero. The same external disjoint witnesses therefore make $V$ the unique maximal weak completion of the repaired row. For the full $V$, the weak maximality argument needs no randomized sheet selection: for each modular disjoint witness and prescribed target, one of the 32 assignments already occurs in $V$.

The repairs and maximality here are restricted to the specified finite integer interval. They provide dense finite saturated layers and do not furnish a compatible infinite cubic-density sequence.

## Exact finite instances

The checker in verify_ordinary_bose_lifts.js compares all actual triples, scans every external-residue integer in the full two-sheet interval for exact five-vertex signed witnesses with disjoint old supports, and separately verifies each possible one-twin extension. Conservative greedy matching gave the following certified instances. The numerical lists are the ordinary lifted vertices before the optional addition of one twin.

- For $q=23$, $N=12166$, all 24286 external-residue sites have at least 1 disjoint witnesses. The row is `1484, 1606, 5274, 5643, 6129, 6359, 7345, 7483, 7822, 9156, 10572, 10983, 11009, 12167, 12302, 12574, 13346, 13368, 16276, 17252, 17526, 22632, 23234`.
- For $q=41$, $N=68920$, all 137758 external-residue sites have at least 2 disjoint witnesses. The row is `1, 1817, 2116, 8931, 20482, 23121, 26185, 29824, 30304, 31972, 37631, 38020, 38569, 38666, 47010, 47238, 47521, 50144, 51348, 52198, 55970, 61756, 63275, 67076, 71101, 89959, 92564, 98000, 100366, 103878, 108901, 111533, 115408, 116579, 120467, 120696, 121010, 122040, 124560, 131861, 134954`.
- For $q=47$, $N=103822$, all 207550 external-residue sites have at least 2 disjoint witnesses. The row is `1, 4677, 6861, 8373, 9919, 11741, 12015, 12537, 17681, 17793, 18102, 26533, 28397, 29192, 33624, 38361, 38798, 39183, 43883, 49874, 51041, 54074, 60656, 65057, 66286, 73855, 77170, 82440, 85814, 85863, 90170, 95036, 96971, 97305, 114552, 115797, 130536, 131679, 133830, 136818, 149717, 150144, 161916, 165881, 182569, 199399, 201527`.

For the 41- and 47-point rows, deleting any single old vertex still forces all strong maximal completions to have respectively 42 and 48 vertices. The checker verifies actual integer equality and six-distinct support, without using a bound from a curve to certify these examples.
