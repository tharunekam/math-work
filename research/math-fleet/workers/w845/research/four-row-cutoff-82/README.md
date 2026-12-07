# Four freely changing rows through degree 82

Let the nine normalized sign rows have weights 1 through 9. Write $D$ for the donor in **donor-5.txt**, whose product is flat through 136 and has coefficient $-5$ at degree 137. The row strings omit the constant signs. Flatness means that every product coefficient belongs to $\{-1,0,1\}$.

**Every signing flat through 137 differs from $D$ in at least five distinct rows by weighted degree 82.** After degree 82 the statement permits every sign in all nine rows to vary. It also permits every target coefficient to vary within the allowed set, starting at the constant-one prefix. Replacing $x$ by $-x$ gives the same bound relative to the reflected donor.

The search exhausts all 126 choices of four movable rows through 82. A smaller movable set is included by enlarging it to four. Direct forward multiplication yields 195,439 flat prefixes counted across choices, or 177,154 distinct raw words. No enumeration budget is reached. Grouping by the raw signs through degree 54 gives 635 groups.

For each prefix, let $P_j$ be its truncated inputs, $A=\prod_jP_j$, and $Q_j=\prod_{i\ne j} P_i$. All new terms have degree at least 83, and two new terms have degree at least 166. Hence through 137 the full product is exactly

$$ A+\sum_j Q_j X_j. $$

Each new raw sign in $X_j$ gives its own shifted cofactor column. Include a negative unit column at each position where the unsigned restricted-partition number is odd, to allow either target sign. At all other positions the target must be zero. The columns use cofactor degrees at most 54. For a fixed raw prefix the problem is exactly $b+\sum_i s_i v_i=0$, with $b$ the coefficients of $A$ at degrees 83 through 137 and each $s_i\in\{-1,1\}$.

The initial filter searches numerically for integer vectors $q$. It eliminates a word only after checking the strict integer inequality $|q\cdot b|>\sum_i|q\cdot v_i|$. All 176,290 initial rejections use this test; 864 words survive on the reference build. For each survivor the tail program enumerates the signs degree by degree, tests the actual coefficient at that degree, and updates all later residuals. Its two pruning rules are absolute coordinate bounds and the same integer projection restricted to columns still available. Each cached direction has a separately computed radius for every remaining suffix. All 864 searches close after a total of 2,069,990 visited nodes. There are no capped cases or degree-137 witnesses.

Floating-point operations propose directions only. At search depth $l$ the contribution of past target choices has already been removed from the residual. All projection checks use signed 64-bit sums and $|q_i|\le1000$. The unsigned partition count through 137 is at most 27,885,941. Even the coarse bound $1000\cdot55\cdot(10\cdot55)\cdot27,885,941$ for the sum of all absolute column contributions fits in a signed 64-bit integer. Ordinary multiplication uses signed 32-bit coefficients. Each is a signed sum over a subset of the same partitions and lies within that range.

Run **python3 replay.py** in a writable directory with a C++17 compiler. The script streams the early catalog and writes only the survivors to a temporary file. It verifies the exhaustion of every initial choice and every remaining tail. As a positive control, it directly constructs a tail from the same raw82 donor after adding four to the last target coefficient test, then recomputes all nine factors with Python integers. The returned unshifted coefficient is $-5$. This control uses a different terminal test from the theorem.

Run **python3 check-early.py** to enumerate the early words again by the independent logarithmic-derivative recurrence and compare all 195,439 catalog entries, including their exact multiplicities.

This is a necessary condition for an unrestricted degree-137 witness. The existence of such a witness and the original infinite signing problem remain open.
