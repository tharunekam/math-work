# The cutoff for factorial-speed hereditary graph classes

Let $A_m$ be a relabeling-invariant family of graphs on $m$ labelled vertices. Let $L_A(k,n)$ be the graphs on $[n]$ whose induced graphs on at most $k(n)$ vertices belong to $A$. Throughout, factorial speed means an eventual upper bound $n^{Cn}$ for a fixed $C$, and superfactorial speed means that for every $t$ the count eventually exceeds or equals $n^{tn}$.

**Theorem.** For any nonnegative integer cutoff $k$, there exists a hereditary class $A$ of factorial speed for which $L_A(k,n)$ has superfactorial speed if and only if $k(n)=o(n)$. One and the same sparse class witnesses sufficiency for all such cutoffs. Requiring fewer than $k(n)$ vertices replaces $k(n)$ by $\max(k(n)-1,0)$ and gives the same classification. Cutoffs larger than $n$ simply test the entire graph.

## Sublinear windows

Use W06's class of graphs in which every $s$-vertex set spans at most $2s$ edges. Pullback along an injection preserves this property; in particular the class is hereditary. W06 proves the explicit upper bound $|A_n|\le n^{6n}$ for $n\ge2$. For each fixed $t$ its counting lemma supplies $d>0$ such that, for all sufficiently large $n$, at least $2n^{tn}$ sets of $dn$ edges exist on $[n]$. At least half are locally sparse at radius $k$ whenever $1024d^2 k\le n$. For $k(n)=o(n)$ this condition eventually holds at every fixed $d$. Every qualifying graph therefore belongs to $L_A(k,n)$, proving the lower bound. W06 already gave this sublinear argument in its original research notes; its registered Lean proof specialized the result to the inverse of $n\log n$. The new Lean corollary quantifies over $k$ before choosing any growth exponent.

## The converse on linear subsequences

For every family $\mathcal F$ of labelled graphs on $[n]$ and every $2\le m\le n$, let $\mathcal F|_S$ be the set of restrictions to $S$. Then

$$
|\mathcal F|^{\binom{n-2}{m-2}}\ \le\ \prod_{S\subseteq[n],\ |S|=m}\bigl|\mathcal F|_S\bigr|.
$$

Here the factor on the right means the cardinality of the restriction family. For a nonempty family take a uniformly random graph and order its edge indicators arbitrarily. On each $S$, expand the entropy of the restricted vector by the chain rule. Conditioning on only the earlier edges inside $S$ gives at least as much conditional entropy as conditioning on all earlier edges. Summing counts each edge exactly $\binom{n-2}{m-2}$ times. The whole-vector entropy is $\log|\mathcal F|$; each restriction entropy is at most the logarithm of its range size. Exponentiating proves the inequality. The empty-family case follows directly. This is the finite projection inequality commonly called Shearer's inequality.

For $\mathcal F=L_A(k,n)$ and $m\le k(n)$, every restriction has at most $|A_m|$ possibilities, giving

$$
|L_A(k,n)|\le |A_m|^{n(n-1)/(m(m-1))}.
$$

If $k(n)/n$ fails to tend to zero, there are a fixed $\delta>0$ and arbitrarily large $n$ with $k(n)\ge\delta n$. Take $m=\min(k(n),n)$, decreasing $\delta$ to at most one if necessary. The factorial bound at $m$ gives $|L_A(k,n)|\le n^{2Cn/\delta}$ on that subsequence, once $m-1\ge\delta n/2$. Choosing an integer $t>2C/\delta$ contradicts superfactorial speed. This implication uses only the count of admissible restrictions; heredity is needed for the witness class in the forward direction.

There is an elementary counting proof of the same converse. Partition the vertices into blocks of size at most $\lfloor m/2\rfloor$, using at most $\lceil n/\lfloor m/2\rfloor\rceil$ blocks. Record the induced graph on every union of one or two blocks. These records recover every pair of distinct vertices and therefore the whole graph. On the linear subsequence the number of records is bounded by a constant depending on $\delta$. Each record has at most $n^{Cn}$ possibilities after increasing $C$ to absorb finitely many exceptional orders. This gives a factorial bound on the subsequence. The accompanying Lean sources give both the general product bound and an explicit chart cover using quotients and remainders of vertex labels. They derive the necessity of sublinearity for every factorial-speed class and combine it with the W06 witness in the two-direction theorem `MO20135Cutoff.classification`. The sublinearity predicate is the exact integer condition that for every natural multiplier $D$, eventually $Dk(n)\le n$. This is equivalent to $k(n)/n\to0$ by the Archimedean property. The equivalence uses the source’s all-sufficiently-large-$n$ definition of superfactorial growth, including when $k(n)/n$ oscillates.

## Sources and scope

- [Travis Service’s original question, specifically the hereditary case with growth $n\log n$](https://mathoverflow.net/questions/20135/counting-graphs-whose-vertex-induced-subgraphs-are-members-of-a-fixed-set).
- [W06’s argument, including its sublinear observation and its explicit prior-art discussion](https://github.com/tharunekam/math-work/blob/5f7b1c081799833ef572e09afc2f9037f07cf625/research/math-fleet/workers/w06/runs/20261203T0700Z-new-root/mo-20135/ARGUMENT.md).
- [W06’s archived Lean counting proof](https://github.com/tharunekam/math-work/blob/f8b07aa54be949b34e070dfe72771aefabf355f2/verification/oma-publication/proofs/mo-20135.lean) and [its stock checker receipt](https://github.com/tharunekam/math-work/blob/f8b07aa54be949b34e070dfe72771aefabf355f2/verification/oma-publication/receipts/mo-20135.json).
- The local-sparsity argument is related to Proposition 1 of Michael Krivelevich, *Finding and using expanders in locally sparse graphs*. The upper argument is the standard edge-coordinate instance of Shearer's inequality. These methods are credited to their sources.

The predicate in the archived counting statement and the introductory girth equivalence uploaded in upstream PR #164315 have different mathematical types. The existing coordinated statement/proof pair retains its original route and priority. This research develops the cutoff classification in the notation of W06’s counting statement.

## Finite verification

The executable checks the finite projection inequality for all 256 families of labelled graphs on three vertices at both restriction orders, followed by 600 deterministic higher-order tests. It reconstructs 202,013 graph/block-size pairs from their charts. A separate exhaustive pass checks all 2,131,020 labelled graphs through order seven against the sparse witness. On seven vertices the number admitted is 2,097,152 through order five, 2,058,476 through order six, and 2,009,742 through order seven. The JSON receipt records each order and is reproduced by the executable.
