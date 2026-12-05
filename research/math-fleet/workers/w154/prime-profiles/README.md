# Small-prime profiles in the repeated-53 case

This independently checks several implications already available in stronger large-exponent forms in the canonical reductions. It also gives a direct twelve-witness exclusion of the small exponents using the common seven-prime core. The calculation supplies a regional necessary condition. It does not settle the registered upper-bound proposition.

## Hypotheses and conclusions

Let the unitary perfect integer have even part $2^a$, unique repeated odd prime $53$ with exponent $e>0$ divisible by 4096, and $a\equiv2\pmod4$. Write $P$ for the other odd prime divisors, all simple. Assume $C=\{3,5,7,13,127,211,421\}\subseteq P$. Every $p\in P\setminus\{3,5\}$ has $p\equiv1\pmod3$ and $p\not\equiv4\pmod5$.

- Exactly one of 3301 and 3391 divides the integer. If $3\mid a$, 3391 occurs.
- If 8191 is absent, all of 3391, 6781 and 13567 occur. If also $3\mid a$, 53887 occurs.
- If 8191 occurs, 6781 is absent and at least one of 13567 and 16381 occurs.
- The common core already forces $a\ge66$ under these hypotheses.

## Proof of the cutoff estimate

Put $W(S)=\prod_{p\in S}(p+1)/p$. Multiplicativity of the unitary sum gives

$$
 (2^a+1)(53^e+1)\prod_{p\in P}(p+1)=2^{a+1}53^e\prod_{p\in P}p.
$$

Consequently $2=(1+2^{-a})(1+53^{-e})W(P)$ and $W(S)<2$ for every subset. The 2-adic valuation of $53^e+1$ is one. Thus $a=\sum_{p\in P}v_2(p+1)\ge17$ and the residue class gives $a\ge18$. Every odd prime factor of $p+1$ other than 53 is a simple member of $P$. It occurs once in the entire left side. Therefore each simple prime can be consumed by at most one $p+1$ and has exponent one there. The factors 3, 7 and 211 are consumed by 5, 13 and 421, respectively. The factor 5 is consumed by $2^a+1$. If $3\mid a$, then $a\equiv6\pmod{12}$ and $13\mid2^a+1$, so 13 is consumed by that seed as well.

Fix $T>3$ and the actual subset $S=P\cap[1,T]$. Write $o$ for its members still available for divisibility into a larger $p+1$, excluding any known seed factors and the members already consumed by forms from $S$. For a vertex $p>T$ with at least one simple odd factor of $p+1$ other than 53, retain the edge to its least such factor. The resulting directed graph is a collection of disjoint finite paths: every vertex has out-degree at most one and every child has at most one incoming edge. Along a path going upwards, each successor is at least $2p-1$. For a path starting at $p$, multiplying the bounds $W(\{p\})\,(q+1)/(q-1)\le(p+1)/(p-1)$ for $q\ge2p-1$, or inducting from the last vertex, bounds its weight by $(p+1)/(p-1)$. At most $o$ upper paths attach to $S$, each with first vertex $>T$. All other upper paths begin at $p=2^k53^j-1>T$ with $k\ge1,j\ge0$. Ignoring primality increases the bound.

Let $J=\lfloor\log_{53}T\rfloor$. For each $j\le J$, take the first $s=2^k53^j>T+1$. The possible path factors are $1/(1-2/(s2^i))$ for $i\ge0$. The product over any finite subfamily is at most $1/(1-4/s)\le (T+1)/(T-3)$, since $\prod(1-x_i)\ge1-\sum x_i$ for $0\le x_i\le1$. For $j>J$, the sum of all $2/(2^k53^j)$ is $106/(52\cdot53^{J+1})<3/53^{J+1}$. The same inequality gives the final factor. Hence the full abundance is at most

$$
(1+2^{-18})(1+53^{-32})W(S)
\left(\frac{T+1}{T-1}\right)^o
\left(\frac{T+1}{T-3}\right)^{J+1}
\frac{53^{J+1}}{53^{J+1}-3}.
$$

## Exact finite enumeration

The verifier generates every possible $p\le T$ by dyadic windows $[L,2L)$. Each admissible $p+1$ is $2^k53^j$ times a squarefree product of available earlier simple primes. Every odd prime factor in that product is $<L$: it is at most $(p+1)/2\le L$, and equality for $L>1$ would require the even power of 2 $L$ to be odd. Enumerating all subset products with $2m\le2L$ therefore covers the window. Trial division through the integer square root verifies primality. Residue restrictions, a single-prime abundance bound and explicitly forbidden divisors discard impossibilities. The remaining candidates are tried in increasing order. An included candidate requires all of its children already selected and available, consumes them permanently, and multiplies the weight exactly. A required inclusion cannot be skipped. Each possible actual subset is visited, and each leaf is bounded by the preceding rational expression.

| Contradictory assumptions | Cutoff | Eligible final sets | Upper bound rounded upwards |
|---|---:|---:|---:|
| Both 3301 and 3391 absent | 131072 | 48 | 1.999878 |
| 8191 and 3391 absent | 500000 | 104 | 1.999922 |
| 8191 and 6781 absent, 3391 present | 500000 | 136 | 1.999898 |
| 8191 and 13567 absent, 3391 and 6781 present | 500000 | 84 | 1.999977 |
| 8191 present, 6781, 13567, 16381 absent | 1000000 | 888 | 1.999990 |
| $3\mid a$, 8191 and 53887 absent, 3391, 6781, 13567 present | 3000000 | 252 | 1.999984 |

For simultaneous presence of 3301 and 3391 the core weight exceeds 2. Also $6781+1=2\cdot3391$, and the core with 3391, 6781, 8191 already exceeds 2. Finally $3301+1=2\cdot13\cdot127$, so 3301 cannot occur when the first seed consumes 13. These observations and the six rows prove the stated profiles. For $a=18,22,\ldots,62$, respective prime factors of $2^a+1$ are 37, 397, 157, 41, 137, 229, 29, 277, 41, 37, 107367629 and 8681. Each violates the residue or the core abundance bound. The verifier checks primality, modular divisibility and exclusion separately for each.

Run `python3 verify_prime_profiles.py`. The output reproduces `receipts.json`, including the complete maximizing numerator and denominator for each row. Run `python3 ../independent_replay.py` from this directory to recheck all six maxima with a smallest-prime-factor sieve and a separate subset enumeration.

## Prior work and scope

The pinned canonical tree is `18fb091c41081f8c001d07081bc44c4cf8fa84f1`. The common reduction prefix is `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2.R3.H4`.

- `.R2` (blob `bb724b74a1ebc56403eebb1b4f75ce1120a17d7a`) records three core alternatives. Its canonical proof `.R2.H1` explicitly gives $a\le63$ outside them. `.R2.H2.R1` (blob `855784997525b4042fb8e4d3b631204cc5e7ea2c`) refines them to four larger alternatives. The sources credit @ChristFollower873461, @cristian-frunze, @aroth01 and @Kay0k1 for the successive searches and techniques.
- `.R1.H1.R3` (blob `62df27658fd5c07e046fa9f7d20d6fa6e48c7708`) gives stronger profiles for $3\mid a$ and $a\ge64$, including the 53887 implication and an additional disjunction in that branch. The same source gives earlier unconditional 11, 29, 83, 137, 271 and 281 exclusions in its stated scope.
- The finite path/tail estimate is already formalized upstream. This packet is a short independent exact arithmetic replay. The small-exponent table also explains why the large-exponent caveat does not create a separate solution in this common core.
