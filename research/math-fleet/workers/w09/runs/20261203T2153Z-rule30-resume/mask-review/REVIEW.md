# Independent mathematical review of the Rule 30 free mask language

**Verdict.** The all-length conditional counting theorem in w09's report passes review. Its rate 1.354 improves the earlier w09 estimate. For genuine Rule 30 histories, existing public work already gives a smaller exponential rate for exactly the same western word count. The sharp rate of w09's one-cell relaxation is approximately 1.34809273458. Neither that sharp rate nor the public genuine-history bound establishes any corresponding lower bound for the single-seed orbit.

## Scope and sources

All four w09 files were read at commit `be9866246abf6ae46b194f3da39aa2f47fbaed66` of [tharunekam/math-work](https://github.com/tharunekam/math-work/tree/be9866246abf6ae46b194f3da39aa2f47fbaed66/research/math-fleet/workers/w09/runs). The first three are in `20261203T1812Z-rule30-mask-language`. The fourth is in `20261203T1722Z-rule30-masked`.

| File | SHA-256 of retrieved bytes |
|---|---|
| MASK-LANGUAGE.md | `058ae893b61f2f58ee3fd7e80983f567193e931a62ed9864f3cd20ea0db4c875` |
| mask_language.js | `e9282b1ac3b947c94a8f6b2f766d704ca234aaf1ac2609f3e7ae4367eda27644` |
| receipt.json | `3540b152e4074885d5f1f2e96e4677b29c6ec7f046d46c3e2a6dee4c59a33f62` |
| MASKED-WITNESSES.md | `7ff0285c4c0c95a60a20c52334437332e966b0f567ecf99dd5d7a1a911b41fc4` |

**Prior result on the same seed quantity.** The public kit defines `row w t` using the sites indexed by `List.range (w+1)` and negation. Its `language w` contains each length-$(w+1)$ binary word that occurs at some age, and $H(w)$ is the length of this list. Thus w09's $D(m)$ equals $H(m)$ exactly. Both include the center and site $-m$. [Rule30HorizontalWords at the PR base](https://github.com/WolframInstitute/Rule30PrizeKit/blob/a3cb8cac34ceb391a6a1e7fa99f845898c2913b3/lean/Ruliology/CellularAutomata/Rule30HorizontalWords.lean)

The base already contains a genuine-history channel bound with rate $63/53$. Open PR #533 by Krzysztof Woś contains `seven_cell_sharp_channel_bound`, which gives every prescribed center driver of length $m$ a covering list of at most $10(13/11)^m$ possible masked-OR outputs of genuine histories from arbitrary rows. Its `seven_cell_sharp_count` gives $H(m)\le T+P\lfloor10(13/11)^m\rfloor$ if $P>0$ and $c(t+P)=c(t)$ for every $t\ge T$. Its `problem1_of_seven_cell_sharp_growth` states that $H(m)/(13/11)^m$ unbounded implies Problem 1. For prescribed $c$, the kit's observable $c\lor a$ is the coordinatewise XOR of $c$ with w09's $e$, giving a bijective relabeling. The rate $13/11$ is asymptotically stronger for the actual seed. The larger prefactor makes the two displayed finite-width bounds distinct. GitHub showed the PR open at the time of review. This review did not independently build either public module. [Seven-cell module in the PR base](https://github.com/WolframInstitute/Rule30PrizeKit/blob/a3cb8cac34ceb391a6a1e7fa99f845898c2913b3/lean/Ruliology/CellularAutomata/Rule30SevenCellChannel.lean) · [PR #533](https://github.com/WolframInstitute/Rule30PrizeKit/pull/533) · [Sharpened source at inspected head](https://github.com/krzysztofwos/Rule30PrizeKit/blob/68f96d8d69e5df6a1026c4e6de2aae5cc8414173/lean/Ruliology/CellularAutomata/Rule30HorizontalHearingSharpened.lean)

Those public channel bounds use additional eastern cells. The one-cell sharpness calculation below studies the larger language allowing a fresh arbitrary input at site 2 each tick. A targeted public-source search found no matching exact one-cell exponent. The search does not establish priority.

## 1. Counting output words

Fix the $m$ driver bits $c_0,\ldots,c_{m-1}$. Let $a$ and $b$ be the bits at sites 1 and 2. With $b$ free at each tick, $a'=c\mathbin{\oplus}(a\lor b)$ and $e=(1-c)a$. If $a=0$, either next state is possible. If $a=1$, the next state must equal $1-c$. Union over the possible current states after each observed mask prefix gives the transition table. An absent entry means the prefix has no such extension.

| Driver | Possible current states | On output 0 | On output 1 |
|---|---|---|---|
| 0 | $U=\{0,1\}$ | $U$ | $B=\{1\}$ |
| 0 | $A=\{0\}$ | $U$ | — |
| 0 | $B$ | — | $B$ |
| 1 | $U$ | $U$ | — |
| 1 | $A$ | $U$ | — |
| 1 | $B$ | $A$ | — |

The initial state set is $U$. Each admissible emitted word determines one path through this subset automaton. Different emitted prefixes have disjoint extension words, even when they end in the same subset. Thus the counts $(u,a,b)$ of words by terminal subset evolve under
$$
F_0(u,a,b)=(u+a,0,u+b),\qquad F_1(u,a,b)=(u+a,b,0).
$$
The free-language size is the coordinate sum. Counting raw binary-input trajectories instead would count some emissions multiple times.

## 2. Run estimates and endpoints

Starting from $U$, after $L\ge1$ whites the counts in $(U,B)$ are $(1,L)$. Starting from $A$ they are $(1,L-1)$. One further black maps $U$ to $U$ and $B$ to $A$ with no branching. A second black sends every prefix to $U$, and every additional black preserves it. Assign potential $1$ to $U$ and $w=37/50$ to $A$, and put $r=677/500$.

| Initial state | Terminal potential after $0^L1$ | Terminal potential after $0^L11$ | Number of final words after $0^L$, $L\ge1$ |
|---|---:|---:|---:|
| $U$ | $1+Lw$ | $L+1$ | $L+1$ |
| $A$ | $1+(L-1)w$ | $L$ | $L$ |

The first two potential columns are bounded by the input potential times $r^{L+1}$ and $r^{L+2}$ respectively. Rational cross multiplication verifies the six two-row base comparisons for each block type at $L=1,2,3$. For $L\ge3$ the ratios of successive linear expressions are at most $4/3$. In particular, for $1+(L-1)w$ this follows from $3w\le1+(L-1)w$, using $w\le1$. Since $4/3<r$, induction gives every $L$.

Trailing $L=0$ admits the unique empty word from either state. Thus the trailing factor reduces to the two inequalities $L+1\le2r^L$ and $\max(1,L)\le2wr^L$. Check $L=0,1,2,3$, then the same ratio argument applies. Leading black ticks preserve the initial singleton prefix in $U$. Summing potentials over prefixes at each completed block and applying the trailing factor gives $N(c)\le2r^m$ for every driver, including the empty, all-black, and all-white words.

## 3. Triangular inverse and eventual periods

Write $W=(x(s,0),x(s,-1),\ldots,x(s,-m))$, fix $E=(e_0,\ldots,e_{m-1})$, and compute the synthetic center by $u(t+1,0)=u(t,-1)\oplus u(t,0)\oplus e_t$. All sites to its left use the ordinary rule. The output is $C=(u(0,0),\ldots,u(m,0))$, with $m+1$ coordinates.

For each $h$, flipping the initial bit at $-h$ first reaches the center at tick $h$. At time $t<h$ the rightmost affected position is exactly $-h+t$. The next site sees the changed bit in its left input and identical center and right inputs, so its value flips. The same reasoning applies on the final step with the forced center rule. The finite light cone excludes all initial bits farther west. Hence $C_h=W_h\oplus f_h(W_0,\ldots,W_{h-1},e_0,\ldots,e_{h-1})$, and $C_0=W_0$. Successive recovery proves a bijection in $W$ for each fixed $E$.

The actual center update agrees because $c\lor a=c\oplus(1-c)a$. Consequently a fixed pair $(C,E)$ allows at most one actual $W$. The JS file also tests a converse uniqueness at fixed $C,W$. This follows by evolving the western interior from $W$ under the prescribed center boundary $C$ and recovering each $e_h=C_{h+1}\oplus C_h\oplus u(h,-1)$. All these initial and terminal indices lie in the available light cone.

A fixed $C$ has at most $N(C_0\cdots C_{m-1})$ possible masks and therefore that many distinct western words. Under a hypothetical onset $T\ge0$ and period $P\ge1$, partition the ages $s\ge T$ by $(s-T)\bmod P$. Within each residue class the entire $(m+1)$-bit center word is fixed. Each of the $T$ earlier start ages contributes at most one western word, even if its center window crosses the onset. Taking a union yields
$$
D(m)\le T+2P r^m.
$$
There is no requirement that $m\le T$, $m\le P$, or that the period be least. The case $m=0$ uses one center bit and the empty mask. If $D(m)/r^m$ were unbounded, every proposed $T,P$ would be contradicted. The stronger condition $\limsup_{m\to\infty}D(m)^{1/m}>r$ also suffices. Both are hypotheses about infinitely many widths.

## 4. Exact rate of the one-cell relaxation

Let $M(m)=\max_{c\in\{0,1\}^m}N(c)$ and put
$$
q=\left(\frac{3+\sqrt{13}}2\right)^{1/4}.
$$
Then $M(m)\le2q^m$ at every width and $\lim_{m\to\infty}M(m)^{1/m}=q$. The prefactor 2 is sufficient. Its optimality is not part of this result.

**Lower bound.** Over the block $0001$, the nonzero $U,A$ counts, written as a column, are multiplied by $\begin{pmatrix}1&1\\3&2\end{pmatrix}$. It has positive eigenvector $(1,q^4-1)$ and eigenvalue $q^4$, since $q^8-3q^4-1=0$. After one block the actual free start $(1,0)$ gives $(1,3)$, which dominates this eigenvector. Consequently at $4k$ ticks of the repeated driver, $k\ge1$, the word count is at least $q^{4(k-1)}(1+q^4-1)=q^{4k}$. Every prefix on that same infinite driver extends by at least one symbol at each step, so intermediate lengths have lower growth rate at least $q$ as well. Realizability of this free extremizing family by the single seed is not established.

**Upper bound.** Set $G_i=F_i/q$ and $V_{\epsilon}=(1,q^4-1,0)$. For a chronological binary word $s$, define $V_{si}=G_i V_s$. Take the coordinatewise downward closure in the nonnegative orthant of the convex hull of the seven displayed vectors. Each entry in the last two columns bounds the indicated image coordinatewise.

| $s$ | $V_s$ | A bound for $G_0 V_s$ | A bound for $G_1 V_s$ |
|---|---|---|---|
| $\epsilon$ | $(1,q^4-1,0)$ | $V_0$ | $V_0$ |
| $0$ | $(q^3,0,q^{-1})$ | $V_{00}$ | $(V_0+V_{001})/2$ |
| $00$ | $(q^2,0,q^2+q^{-2})$ | $V_{000}$ | $V_{001}$ |
| $000$ | $(q,0,2q+q^{-3})$ | $V_{0000}$ | $V_{\epsilon}$ |
| $0000$ | $(1,0,q^4)$ | $V_{0000}$ | $V_{00001}$ |
| $001$ | $(q,q+q^{-3},0)$ | $(4V_0+V_{00})/5$ | $V_0$ |
| $00001$ | $(q^{-1},q^3,0)$ | $V_0$ | $V_0$ |

All entries follow by substitution. For an exact arithmetic check, $1348/1000 < q < 1349/1000$, since the defining polynomial has opposite signs there and a unique positive root. For each target coordinate minus image coordinate, combine identical Laurent powers. Equality is certified by multiplying by a power of $q$ and reducing modulo $q^8-3q^4-1$. For each remaining term $d q^j$, a rational lower bound is the lesser of $d(1348/1000)^j$ and $d(1349/1000)^j$. Applied to the 42 coordinate comparisons, this certifies 28 equalities and 14 strict inequalities. Every strict lower bound exceeds $1/100$. This includes the two convex combinations. The minimum strict lower bound returned by the accompanying checker is $10140378433883191/503824912539062500$.

Both maps are positive and linear, so the table proves invariance of this downward-closed convex set under both normalized maps. The start vector multiplied by $q^3$ is dominated by $V_0$. Each vertex coordinate sum is at most $2q^3$, checked in the same rational interval. It follows for every driver and endpoint, including any final run of whites, that the unnormalized count at length $m$ is at most $2q^m$. The block lower bound proves asymptotic sharpness. The same invariant set contains positive multiples of each coordinate basis vector, so it also gives joint spectral radius $q$ for the two nonnegative counting matrices.

The sharpened consequence $D(m)\le T+2Pq^m$ under eventual periodicity follows by using this bound in Section 3. The optimality assertion refers only to the one-cell free language.

## 5. Effect of enforcing more eastern cells

For $K\ge1$, let $M_K(m)$ be the maximum mask count over all center drivers, all initial states on sites $1$ to $K$, and independently chosen boundary bits at $K+1$ on successive ticks. Each retained cell obeys Rule 30. Define $M_\infty(m)$ analogously using genuine histories from arbitrary bi-infinite rows.

Projection from $K+1$ retained cells to $K$ gives $M_{K+1}(m)\le M_K(m)$. In fact the individual languages at fixed driver stabilize for $K\ge m$. The readouts use site 1 only through time $m-1$. Its eastern initial light cone lies in sites $1,\ldots,m$, so any relaxed trajectory's outputs are reproduced with those initial sites and the same center driver. To realize that driver on a full row, prescribe its first bit at site 0 and recover the needed initial western bits using the triangular inverse of Section 3 with the relaxed mask through time $m-2$. Extend both sides arbitrarily. Forward induction gives the prescribed center and the same site-1 readouts through time $m-1$. The $m=0$ case is the unique empty word. Thus $M_K(m)=M_\infty(m)$ for $K\ge m$.

Splitting any output word and its driver at tick $m$ gives $M_K(m+n)\le M_K(m)M_K(n)$, including for $K=\infty$. Suffixes may start from any admissible state. Subadditivity of the logarithms gives $h_K=\lim_m m^{-1}\log M_K(m)=\inf_{m\ge1}m^{-1}\log M_K(m)$. Taking the infimum over $K$ and $m$ in either order now proves
$$
\lim_{K\to\infty}h_K = \inf_K h_K = h_\infty .
$$
This identifies exactly what progressively wider strips approximate. The limiting rate for arbitrary genuine histories, and its relation to growth along the single-seed orbit, remain separate questions. Monotone convergence alone gives no value for $h_\infty$.

## Reproducibility and limits

Run `python check_review.py` in this directory with Python 3. The independent checks compare labeled mask words and their terminal subsets for all 511 drivers through length 8. Their maximal cardinalities by length are $1,2,3,4,5,7,10,13,17$. The checker verifies 10,922 forced $(W,E)$ triangles through width 6, tests all diagonal flips and prefix endpoints, and checks 1,280 single-seed windows with starts 0 through 127 and widths 0 through 9. Its exact rational tests cover all potential bases and the full algebraic upper-bound certificate.

The original JS uses a 28-bit row window and advances far enough to include the last $m+1$ center bits for start 65,540 at width 27. The two bit orientations and scalar comparison in that source are internal consistency checks. This independent review read the full source and receipt and used the separate small-case checks above. It did not regenerate the full 65,541-start data set or run Lean. No seed-specific unbounded horizontal-growth premise or complete prize proof follows from this review.
