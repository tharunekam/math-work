# Counting finite survivors for an arbitrary driver

Fix any Boolean driver $w$, including its value at time $m$, and identify a width-$m$ western seed with its $m$ cells extended by white forever. If $B$ of the times $0,\ldots,m-1$ are black, exactly $2^{m-B}$ such seeds pass every R2 black-time check in this window. Assigning arbitrary western-neighbour observations at the $m-B$ white times determines exactly one passing seed. This includes $m=0$, and the driver may be nonperiodic.

## Proof

Time zero reads seed cell zero. At time $n$, the neighbour observation depends only on initial cells $0,\ldots,n$. If two rows agree before index $n$, the observations at time $n$ agree exactly when their $n$-th cells agree. After one update their agreement extends through index $n-2$. At index $n-1$ the shared two near inputs leave XOR with the far input, so equality at that new site is equivalent to equality of the old $n$-th cells. At the wall site the two starts have the same external driver. Induction gives the stated dependence and sensitivity.

The map from $m$ seed bits to the first $m$ observed neighbour bits is therefore injective. More constructively, fix the desired observations one at a time and select the unique next seed bit that realizes each observation. This gives a bijection on all $2^m$ words. At a black time $t$, R2 requires the neighbour to be exactly $1-w(t+1)$. Each white time leaves its neighbour bit free. Restricting the trace bijection therefore gives precisely the independent $m-B$ white-time choices, with a finite survivor for every horizon.

For a nonconstant periodic driver, this gives a fraction $2^{-B}$ of passing width-$m$ words and that fraction tends to zero as $m$ increases. The singleton problem fixes a specific western row at a proposed onset. Counting all alternative finite rows gives no guarantee that the actual row eventually fails. It also permits a different finite row at each horizon. R2's open claim concerns one fixed finite row over every time.

## Prior sources and implementation

The sponsor already proves triangular western reconstruction for prescribed drivers, including finite-prefix realization, and counts compatible temporal words by their white-time freedom. The alternating special case has an explicit finite-seed count. The W51 module combines the two arguments directly in the R2 site convention and exposes the finite-seed bijection and cardinality as named Lean declarations. [Driven-west left permutivity](https://github.com/WolframInstitute/Rule30PrizeKit/blob/9cf48d591785a51168f591c763de379ae7bb22b6/lean/Ruliology/CellularAutomata/Rule30DrivenLeft.lean#L336-L409) · [Count of compatible temporal words](https://github.com/WolframInstitute/Rule30PrizeKit/blob/9cf48d591785a51168f591c763de379ae7bb22b6/lean/Ruliology/CellularAutomata/Rule30EntropicBorders.lean#L475-L525) · [Alternating-clock survivor count](https://github.com/WolframInstitute/Rule30PrizeKit/blob/9cf48d591785a51168f591c763de379ae7bb22b6/lean/Ruliology/CellularAutomata/Rule30ZeroBoundary.lean)

The source is `Rule30ForcedWestCylinders.lean`. `wordEquiv` gives the full trace permutation. `survivorEquiv` and `survivorEquiv_apply` identify its restricted coordinates. `cylinder_count` and `finite_survivor` are the two finite conclusions. `trace_of_rows` identifies the trace with any history obeying the R2 update.
