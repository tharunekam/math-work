# Western differences shorten agreement windows on fixed columns

Let `x(t,i)` be the singleton Rule 30 orbit. Fix a lag `p>0` and write
`δ_t(i)` for `x(t,i) ≠ x(t+p,i)`. Suppose that the fixed physical columns
`i,i+1` both agree at this lag on the `n` ages `t,…,t+n−1`. Then
`x(t,i−d)=x(t+p,i−d)` for every natural `d<n`. This is the `s=0`,
`a=t`, `a'=t+p` instance of the sponsor's `ClockNearSquares.agree`.
The strict inequality is important. A discrepancy at `i−d` implies
`n≤d`, and a discrepancy on the fixed pair occurs at some age in the
inclusive interval `[t,t+d]` (apply the implication with `n=d+1`).

Fix any desired saving `M≥0`. Let `m=floor(M/2)+1`, so `m≥1` and
`2m−1≥M`. For every start `A` with `A+p>2m`, the single outer-pair
sweep gives `A≤t≤A+m` and `k∈{2m−1,2m}` with a mismatch at the
physical site `z=k−t−p≤−1`. Thus starts with the following fixed-pair
bounds occur at least once in every `m+1` consecutive ages. Simultaneous
counting across different depths is unnecessary for this implication.

* For columns `0,1`, use `d=t+p−k≥1`. Every agreement length at this
  start satisfies `n≤t+p−k≤t+p−M`. At least one of these two fixed
  columns differs at lag `p` at an age `u∈[t,2t+p−k]`.
* For columns `−1,0`, use `d=t+p−k−1≥0`. Every agreement length at
  this start satisfies `n≤t+p−k−1≤t+p−M−1`. One of these fixed columns
  differs at lag `p` at an age `u∈[t,2t+p−k−1]`.

If the center is `p`-periodic from `N` and `A≥N`, the second fixed-pair
discrepancy must be at site `−1`. The updates of the center at `u` and
`u+p` have the same current and next center bits. If the current center
bit were black, the common OR term would be one and the two western
bits would coincide. Thus `x(u,0)=0`; on this white phase equality of
the next center bits and inequality of the western bits force
`x(u,1)≠x(u+p,1)` as well. This locates a discrepancy at the first
eastern site on a white-center phase. If instead the first eastern
site is `p`-periodic from `N`, the first fixed-pair bound forces the
center itself to differ at a time `u≤2t+p−k`.

For `p=2`, the actual all-late western count supplied by the established
settled-diagonal pairs improves the start quantifier. At least `M+1`
distinct western mismatches give distinct depths `k≥0`: a difference
strictly farther west than `−t−2` is impossible by seed support. The
largest such depth is at least `M`. Therefore the corresponding saving
holds at **every** sufficiently late start. For general `p` this proof
selects a suitable `t` in `[A,A+m]`. Replacing `t` by `A` in the saved
upper bound would lose up to `2m` ticks.

In the unrestricted singleton problem the first east column has no
known eventual period. The fixed-pair conclusion permits that column
to supply every required discrepancy while the center remains periodic.
The spatial `010` inverse has a different local input. For example, an
image word `v010` at eastern sites `1,2,3,4` forces the preceding center
bit to be `¬v`: the marker forces the preceding site `1` black, and its
update determines the previous center. A contradiction via these words
needs incompatible eastern marker bits in one late center phase for
each proposed period. A western lag hit does not specify those words.

The fixed-pair reconstruction is prior work in the WolframInstitute
Rule30PrizeKit, commit `9cf48d591785a51168f591c763de379ae7bb22b6`,
`lean/Ruliology/CellularAutomata/Rule30ClockNearSquares.lean`, blob
`8c2af927fc1688afc0c35716bdaf06ea4b6d8c16`, `agree` at line 158.
Its `theorem_A'` (line 180) credits Jen's clocked bound, and `theorem_A3`
(line 210) uses a black later-row depth strictly below the age gap.
Here the actual two-row discrepancy at depth `k` can lie beyond `p`.
The `010` inversion is the kit's `Rule30Equivalents.Preimages.eq_true_of_window`,
blob `f6830215f6c846251187be41397a491a09fa4a90` at that same commit.
The new bounds above are an ordinary mathematical derivation.
