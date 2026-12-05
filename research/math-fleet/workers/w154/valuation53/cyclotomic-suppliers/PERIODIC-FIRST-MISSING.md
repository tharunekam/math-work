# Where a forced supplier chain can first break

Consider a free cyclotomic component of odd support cardinality at $t=1$, with non-squarefree index $d$, $s=d/\operatorname{rad}(d)>1$, $F=s+1$ and $X=4^s$. The [odd-support argument](SECOND-TERMINAL-GAP.md) gives $161280\mid F$, supplies the first thirty vertices, and establishes the same two weight bounds as the [finite path certificate](FINITE-SUPPLIER-PATHS.md). The following refinement proves
\[
645120\mid s+1 .
\]
For a prime-power index $d=q^e$, this also gives $2048\mid q+1$. Indeed $s=q^{e-1}\equiv2\pmod 3$ forces $e-1$ odd, and $(q^{e-1}+1)/(q+1)$ is odd.

## First omission

Write $r=2X-1$, $h=4X-3$ and $p_i=1+2^{i-2}(4X-1)$ for $i\ge3$. Suppose $j\ge13$ is the first missing $p_j$. The two known paths end at $h$ and $p_{j-1}$. Each is a complete subtree below its endpoint: at the terminals the numerator is a power of two, and at every following vertex the numerator is twice its predecessor. The two subtrees have no common vertex.

Let $W$ be the product of $1+1/v$ over the whole component. The two known subtree products are $(1-3/(4X))^{-1}$ and $(1-(1/4-2^{1-j})/X)^{-1}$. Their product exceeds $1+(1-2^{1-j})/X$. An additional vertex $v\le2^{j-1}X$ would therefore put $W$ above $1+1/X$, which is impossible. This excludes all unlisted vertices of binary rank below $j$. It also excludes any unrecorded terminal below rank $j$.

Choose one child of each nonterminal as in the finite path certificate. The resulting disjoint paths cover all vertices. A path begins at an odd terminal rank $k$ with $2^kX-1$. For a recorded endpoint $v=2^kX-c$, with $1\le c<2^k$, the next binary step of exponent $m$ has endpoint $2^m v-1$ at rank $k+m$. Since the part is free, every multiplier below $X$ is a power of two, and its exponent $m$ is odd. Every multiplier at least $X$ is included in the continuation bound below.

## Periodic transitions

For $P\mid F$ let $M=4^P-1$. Then $4X\equiv1\pmod M$. At a rank offset measured relative to $j$, the two initial states are $h\equiv-2$ at offset $2-j$ and $p_{j-1}\equiv1$ at offset $-1$. A binary jump changes a value $v$ to $2^m v-1\bmod M$. Discard a candidate with a common factor with $M$. All tested new vertices exceed $M\le 4X-1$, since their absolute ranks are at least $13$. At offset zero forbid the doubling of the distinguished endpoint $p_{j-1}$; other candidates with the same residue still remain.

At absolute rank $k$ a new terminal has residue $2^{k-2}-1$. Its exponent $2s+k$ must be prime, and is larger than $P$. Thus $\gcd(k-2,P)=1$ is necessary. At odd $k$ this condition already implies $\gcd(2^{k-2}-1,2^{2P}-1)=1$. Every combination of admissible extensions of the existing paths and a new terminal is retained, including choices of distinct labels with equal residues.

These rules depend only on $j\bmod 2P$ and the relative rank. In particular, the jump from $h$ at offset $2-j$ depends on $j$ only through parity and the power of two modulo $M$. The absolute exponent test depends only on $j\bmod P$.

## Bounds on the unexplored paths

Use the normalized reciprocal weight $S=(X-1)\sum_v 1/(v+1)>1-3/X$. A rank-$k$ vertex contributes at most $2^{-k}$. If the earliest still permissible next binary rank of a path is $k'$, give its entire future continuation the upper weight $2\cdot2^{-k'}$. This follows by doubling the lower bound on $v-1$ at each subsequent edge. A nondyadic continuation has multiplier at least $X$ and fits in the same allowance when $X>2^{j+D+2}$ for lookahead depth $D$. All new terminal paths after the horizon together receive at most $(8/3)2^{-K}$ where $K$ is the first odd absolute rank beyond $j+D$.

On each recorded path the product is strictly greater than one plus the sum of its weights divided by $X$, by the path telescoping formula. The same inequality holds for the union of the recorded paths. Thus a state with recorded binary weight at least one is impossible. The initial remaining deficit from one is $2^{1-j}$. The executable scales weights by $2^j$ and uses integer units of $1/(3\cdot2^{D+2})$ after that rescaling. If the total possible upper weight falls below one, its gap is at least $1/(3\cdot2^{j+D+2})$. This contradicts $S>1-3/X$ when $X>9\cdot2^{j+D+2}$.

Here $D\le48$ and the relevant $j$ satisfy $j\le4\cdot2^{\nu_2(F)}+1\le4F/315+1$. As $F\ge161280$, every use satisfies the stated size condition. All pruning bounds are valid for arbitrary finite path lengths.

## Exact replay and the two exclusions

At $P=1260$ and $D=48$, all 2,520 consecutive values $13\le j\le2532$ use 12,556 search nodes. Precisely $433,1153,2521,2523$ retain a branch. Thus the first missing rank must be $1,3,433$ or $1153$ modulo 2520.

For $b=\nu_2(F)$ put $J_b=4\cdot 2^b+1$. In each case below the listed periods divide $F$ and every later test uses $D=24$.

| $b$ | $J_b$ | Still possible after the period-1260 test | Further periods and survivors |
|---|---:|---|---|
| 9 | 2049 | 433, 1153 | 2520 eliminates both in 80 nodes |
| 10 | 4097 | 433, 1153, 2521, 2523, 2953, 3673 | 2520 leaves 2953 and 3673; 5040 leaves 3673; 10080 eliminates it |

So $p_{J_b}$ would be present in both cases. But $C=2^{2^{b+1}}+1$ divides it: $F/2^b$ is odd, hence $4^F\equiv-1\pmod C$, and
\[
p_{J_b}=1+2^{J_b-2}(4^F-1)\equiv1-2^{2^{b+2}}\equiv0\pmod C.
\]
The divisor is proper, since $F\ge315\cdot2^b$ and $C<4^F-1<p_{J_b}$. This excludes both $b=9$ and $b=10$. The prior bound $161280\mid F$ then gives $315\cdot 2^{11}=645120\mid F$.

Run `node periodic_first_missing.mjs` in this directory. The output is [the exact receipt](periodic-first-missing-replay.json). The first finite calculation and the retained classes were independently replayed with signed residues in this executable.

## Limit of a fixed modulus

For any fixed $P$, when $j\equiv3\pmod {2P}$ the offered terminal $2^j X-1$ is $1\bmod M$ and its exponent is $1\bmod P$. The model can end its two prior paths, take this terminal, and double then subtract one at each later rank. Every proposed vertex remains $1\bmod M$. The infinite geometric sum of these future weights equals the initial deficit. No fixed finite lookahead at this one modulus eliminates that model. The survival of such a model does not establish any actual prime forest.
