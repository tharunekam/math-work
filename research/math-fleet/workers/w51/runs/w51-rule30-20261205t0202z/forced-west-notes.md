# Exact starting width for a black run ending in white

Suppose the R2 driver starts with $r\ge1$ consecutive black ticks and is white at time $r$. A western seed of support width at most $K$ can pass all $r$ black-time checks exactly when

$$
K\ge\begin{cases}r & r\text{ odd},\\r-2 & r\text{ even}.\end{cases}
$$

The width convention is that site $j=0$ is the western neighbour at position $-1$, and all seed cells $j\ge K$ are white. The empty western seed consequently passes the two black-time checks of `110`. The same result applies at any chosen onset with $K$ measured at that onset. This analyzes the first complete black run for an infinite family of finite-width starts. Longer starts may pass that run and still fail later. The full R2 conjectures remain open. [Upstream reduction credited to Hee-San](https://github.com/lefttosolve2/open-math-agents/blob/f7111b7ef88d2c8ccfa04cbd4984d9d42d421939/reductions/Rule30.centerColumn_not_eventually_periodic.R2.lean)

## Proof

Write $q=r-1$, and let $b(t)$ be the western neighbour. At each black time the next center is $1-b(t)$. The prescribed block therefore requires $b(0)=\cdots=b(q-1)=0$ and $b(q)=1$. For $q=0$ only the last condition applies.

With a black wall, the stripe $S(j)=j\bmod2$ is stationary. Its trace at site zero is always white. If two western rows agree at $0,\ldots,j-1$, then their traces agree through time $j-1$, and their time-$j$ observations agree exactly when their initial $j$-th cells agree. To see this, advance both rows by one tick. The cells through $j-2$ still agree. At $j-1$ the two rightmost rule inputs agree and the remaining input is the initial bit at $j$. XOR with the shared term preserves both equality and disagreement. At site zero the black-wall update is the negation of site one, with the same property. Induction on $j$ gives the assertion.

Comparing the initial row with $S$ now gives an exact criterion. It must match $S(j)$ at every $j<q$ and have the opposite value at $q$. The cells beyond $q$ are arbitrary. If $q$ is even, the flipped bit at $q$ is black and the smallest possible width is $q+1=r$. If $q$ is odd, the flipped bit is white. For $q\ge3$ the last forced black is at $q-2$, giving width $q-1=r-2$. At $q=1$ both forced cells are white, giving width zero. Filling all later cells with white attains each bound.

For any admissible $K$ there are exactly $2^{\max(K-r,0)}$ passing seeds of width at most $K$. Only the cells from index $r$ through $K-1$ can be chosen freely. For smaller $K$ there are zero.

## Relationship to prior work

The stationary stripe, sensitivity to the first different western bit, and the bound $m+1$ for an all-black drive appear in `Rule30DrivenLeft`. The terminal fall fixes the opposite of the stripe at depth $r-1$, which gives the parity-dependent width formula above. This calculation uses the known left-permutive argument. [Sponsor source](https://github.com/WolframInstitute/Rule30PrizeKit/blob/9cf48d591785a51168f591c763de379ae7bb22b6/lean/Ruliology/CellularAutomata/Rule30DrivenLeft.lean)

`Rule30BlackPhaseEscape` treats the universal black-phase law as an open strengthening. Its isolated-black reduction is equivalent to excluding black observations on an arithmetic progression in a zero-wall evolution. The alternating subcase is the open `Q01`. A finite outward-travelling pulse with a white wake could not supply a counterexample for a nonconstant periodic driver. A black-to-white transition recurs every period and requires a black western neighbour at each occurrence. More generally, the driven-left Jen theorem rules out an eventually periodic western trace for a finite nonzero seed with an eventually periodic driver. The black-time checks constrain only part of that trace. [Universal black-phase escape](https://github.com/WolframInstitute/Rule30PrizeKit/blob/9cf48d591785a51168f591c763de379ae7bb22b6/lean/Ruliology/CellularAutomata/Rule30BlackPhaseEscape.lean#L501) · [Zero-wall progressions](https://github.com/WolframInstitute/Rule30PrizeKit/blob/9cf48d591785a51168f591c763de379ae7bb22b6/lean/Ruliology/CellularAutomata/Rule30IsolatedBlackQP.lean)

## Reproduction

`Rule30BlackBlockWidth.lean` uses the upstream R2 site convention and imports `FormalConjectures.Other.Rule30`. `W51.ForcedWest.passes_iff` gives the forced initial prefix, and `sharp_width` gives the minimum width. `black_ticks_of_R2` and `trace_of_rows` identify these observations in any R2 history during the black window. A separate compiler receipt is needed to establish kernel verification.

Run `python check_black_block_width.py` for an independent finite check using the three-cell update directly. It enumerates all 65,536 rows of width at most 16 and checks the exact counts at each width from 0 through 16 and each run length from 1 through 20. All 340 comparisons passed.
