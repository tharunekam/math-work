# A 267-word component of the integer-flat degree-136 graph

For weight $j=1,\ldots,9$, a raw word specifies coefficients $\pm1$ at positive multiples of $j$, together with constant coefficient one. A word is flat through $h$ when all coefficients of the product through degree $h$ are in $\{-1,0,1\}$. Form the graph on raw degree-136 words with an edge if at most four of the nine raw rows differ. The donor is the word attaining coefficient $-5$ at degree 137 in the archived W845 endpoint classification. The nine strings in **donor-5.txt** omit their constants.

**The connected component of this donor has exactly 267 vertices. Every vertex agrees with the donor in all nine rows through weighted degree 125.** The numbers at graph distances zero, one and two are respectively 1, 156 and 110. Each word admits two choices of raw coefficient at 137, as only weight one divides 137. The resulting product coefficients have this distribution.

| Product coefficient at 137 | Number of extensions |
|---:|---:|
| −13 | 64 |
| −11 | 208 |
| −9 | 200 |
| −7 | 59 |
| −5 | 3 |

Consequently, a sequence of moves changing at most four whole rows at a time, with all intermediate words flat through 136, cannot reach a word that extends flatly through 137 from this donor. The statement concerns one component of a finite graph. Degree-137 signings in other components and infinite signings remain open.

The substitution $x\mapsto-x$ preserves the graph. It changes the raw degree-one sign and therefore gives a distinct 267-vertex component with the negated degree-137 histogram. Applying the substitution changes exactly the five odd-weight rows, so the original and reflected donors are joined when the move budget is raised to five.

## Exhaustion and closure

For each of the 126 sets of four movable rows, freeze the other five donor rows only through degree 125 and enumerate every raw125 word with flat product to that degree. There are 4,243 entries counted across choices of the movable rows, comprising 1,613 distinct raw prefixes. Two independent C++ enumerations reproduce this multiset. None of their per-subset budgets is reached.

For each prefix, allow every remaining sign in every row to vary at degrees 126 through 136. The Python tail enumerator uses ordinary integer arithmetic. Since two new terms start above 125, their product starts above 136. Each new sign therefore acts linearly through the frozen cofactor in these eleven positions. A branch is pruned only when a coordinate exceeds one plus the sum of absolute values of all remaining contributions. Exactly one of the 1,613 prefixes has a completion, namely the donor's raw125. It has 267 distinct completions. The logarithmic-derivative program reproduces the full set of 267 words independently.

Let $B$ be that entire raw125 fiber of flat136 vertices. If a vertex in $B$ had a neighbor outside $B$, the neighbor would share five raw rows with it. Those five rows agree with the donor through 125. The neighbor's raw125 prefix must therefore occur among the 1,613 tested prefixes, and would have a flat136 completion. The unique extendible prefix forces this neighbor to belong to $B$. Breadth-first search using the literal row differences finds every vertex of $B$ from the donor in at most two moves. Exact multiplication at degree 137 gives the table.

The single-move replay independently enumerates all 126 ways to let four whole rows change through 137, with the five other rows completely fixed. Both programs give identical per-subset node counts, leaf counts and terminal values. There are 10,653,820 visited nodes and 2,000 leaves across subsets. Common receipt SHA-256 is 97a59a4b668ed9e61653a39567f4644ee31d06456c70fd8dca3a3c14e8b1b352.

## Independent recurrences

The first C++ program maintains the product of the fixed factors followed by each prefix of the movable factor list. At degree $n$, multiply each partial series by the next row using the already fixed coefficients below $n$. The newly selected signs enter the final coefficient additively. Thus it can enumerate all successful sign assignments at that degree. Absolute intermediate values are bounded by the corresponding unsigned restricted-partition counts. Through 137 all are at most $27,885,941$, within signed 32-bit arithmetic.

The other program maintains $E(F)=xF'/F$ separately for each movable input row and for the target, using $E(F)_n=nF_n-\sum_{0<i<n}E(F)_iF_{n-i}$. It implements these identities in unsigned 64-bit arithmetic. If two constant-one series agree through $n-1$, their logarithmic derivatives differ at degree $n$ by $n$ times their ordinary coefficient difference. Hence a modular equality at the first possible discrepancy implies equality over the integers here: its magnitude is less than $137(27,885,941+1)<2^{63}$. The target is allowed either sign at every odd-partition-parity degree and must vanish at all other positive degrees. Every reported endpoint is also replayed by direct integer multiplication.

Run **python3 replay.py** in a writable directory with Python 3 and a C++17 compiler. The driver compares the complete outputs of both enumerators, including repeated prefixes across row subsets. It also recalculates the component and the endpoint histogram.
