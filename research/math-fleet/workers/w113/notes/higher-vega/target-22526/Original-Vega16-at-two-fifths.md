# The independence-two-fifths equality cases on every physical Vega16 support

Let $w$ be a nonnegative weighting of the original sixteen physical vertices with total mass one. Let $a$ be the maximum weight of an independent set. If $a\ge 2/5$, an unordered half of cost at most $1/50$ exists. Equality holds exactly when the occupied support is a complete balanced blow-up of a five-cycle. In particular every weighting that is positive on all sixteen sites and has $a\ge2/5$ admits a strict sparse half. The result uses the original undirected edge set and allows arbitrary real weights. No minimum degree is required.

The sole critical level is $a=2/5$. For $2/5<a<1/2$, the general independent-set estimate $a(1/2-a)/2$ is strictly below $1/50$. If $a\ge1/2$ an independent half has zero cost. On a balanced complete five-cycle blow-up, the least unordered cost equals $1/50$ by the original five-class reduction. [Razborov, Theorem 3.6 and §4.5](https://arxiv.org/pdf/2104.09406) · [Earlier critical result for the twelve-site mask 22526](https://github.com/tharunekam/math-work/commit/dc4bea6b41cb6ae45278f93b3d8e3ea7dd6fa461)

## Covering all 65,536 physical supports

The checker reconstructs the full physical graph from its prescribed SHA256 and checks every edge of the constructive maps into the original Vega13 and circular targets $A_3$ and $A_4$. Every submask of a domain inherits its map. The union covers 65,420 physical supports. Both target theorems give the sparse-half inequality and the balanced-five-cycle equality classification on the original occupied preimage. The remaining 116 supports include all eight whose previously available weighted result used Bispo's double-apex deletion. Here they are checked directly on their own physical edges. The program also verifies a bijective adjacency- and nonadjacency-preserving map onto the corresponding model for every physical support in the ledger. [Physical original Vega13 equality](https://github.com/tharunekam/math-work/blob/c4ab6fac075b0885dd570397eb5a604dc8658514/research/math-fleet/workers/w113/release/all-weightings/Vega13-equality.md) · [Circular physical maps and rigidity](https://github.com/tharunekam/math-work/commit/5e807ced8f8f60328f7a0ed422bec3f557dade6d)

| Occupied sites | Physical masks | Induced models | Maximal independent sets across models | Signed price cells |
|---:|---:|---:|---:|---:|
| 12 | 18 | 5 | 92 | 373 |
| 13 | 46 | 12 | 232 | 1,535 |
| 14 | 39 | 12 | 262 | 2,407 |
| 15 | 12 | 5 | 127 | 1,502 |
| 16 | 1 | 1 | 30 | 436 |
| **Total** | **116** | **35** | **743** | **6,253** |

Each of the 116 supports is outside the union of the given original target domains. The exact eliminations below give strictness whenever every occupied site has weight below $1/5$. If any occupied site has weight at least $1/5$, use it as a one-site twin class in the heavy-twin theorem. That theorem gives strictness outside the balanced complete five-cycle case, with the original physical adjacencies. [Heavy-twin theorem](https://github.com/tharunekam/math-work/blob/45510bb21977e73aa4b4d23fec9efdfa7941b35f/research/math-fleet/workers/w113/notes/higher-vega/Heavy-twin-stability.md)

## Linear necessary conditions for equality

Fix the exact occupied support $S$, and take an arbitrary independent set $I$ of maximum weight. Every occupied weight is positive, so $I$ is inclusion-maximal. Suppose every $w_i<1/5$ and $a=w(I)=2/5$. For $y$ outside $I$, put $p_y=w(I\cap N(y))$. Equality would require all three statements below.

1. Every occupied outside price is strictly above $1/10$, by the cheap-start saving.
2. If $J\subseteq S\setminus I$ is independent and all $p_y\le1/5$ on $J$, with at least one strict price, then $w(J)<1/10$. Otherwise take all of $I$ and a tenth of $J$ including positive mass at a strictly discounted site. This is a half costing strictly less than $1/50$.
3. Some $x\in I$ has at least $1/10$ of neighbours outside $I$ at price exactly $1/5$. This is the exact tied-neighbourhood consequence of the large-independent-set argument. [Weighted proof and explicit gap](https://github.com/tharunekam/math-work/commit/8d998787c157aaa33ccb7412f683548e5b891a57)

Enumerate every actual outside pattern $P=I\cap N(y)$ together with its complement in $I$. Complementary prices sum to $2/5$. A singleton (or empty pattern) is automatically strictly cheap because every occupied individual weight is less than $1/5$. Its complement is strictly expensive. For the other complementary pairs enumerate all three signs relative to $1/5$. Discard sign patterns contradicting strict monotonicity of weight when one subset properly contains another, as well as those giving no tied outside vertex. A surviving branch fixes which outside sites are cheap, tied or expensive. For the second requirement we need only the maximal independent subsets of the cheap-or-tied vertices containing at least one strictly cheap site. Every other eligible set extends inside that induced graph and preserves its strict site. The weight of every maximal independent subset of $S$ is at most $2/5$.

These finite conditions are linear. In 6,245 of the 6,253 sign cells the common linear constraints already contradict strict positivity without choosing $x$. In each remaining cell, branch over each possible $x\in I$ with a nonempty tied neighbourhood and add the necessary lower bound on that precise tied mass. The eight cells produce twenty such branches. All are impossible. Four of those eight cells occur on full support, two each for physical owner masks 19136 and 37312. Thus every hypothetical nonbalanced equality case at the critical level has been excluded.

## Exactness and reproduction

Scale the linear row $k\,w(P)\le r/10$ to the homogeneous coefficient vector $(r-10k\,\mathbf1_{v\in P})_{v\in S}$. Retain a flag for strict rows. Each certified contradiction gives a nonnegative integer linear combination of these vectors which vanishes in all physical coordinates, with positive total coefficient on the strict rows. Its value at the hypothetical weighting would be both zero and strictly positive. The full certificates contain 35,434 positive multiplier terms with maximum integer coefficient five. The contradiction packet SHA256 is `7f9b7a2632a6484d99165bfc54f467b4786b5c6d3553f31f332a69645fa045ec`.

Run `python verify_all_physical_critical.py` to load the registered compressed packet, recheck the original positive maps, enumerate all 65,536 supports, identify the isomorphisms, rebuild the 743 maximizing-set possibilities and check every exact coefficient. No optimizer is used during verification. The independent replay is `all-original-critical-replay.json`. Its `domains` lists every original mask and representative. Each owner records its count of surviving price patterns, number requiring a chosen tied neighbourhood, and number left open. The optional `--generate` mode can regenerate the positive duals using SciPy. All reported conclusions use checked integer identities.
