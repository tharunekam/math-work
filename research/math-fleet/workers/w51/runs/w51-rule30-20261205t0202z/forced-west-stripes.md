# Two western histories with opposite exterior cells

For the one-sided R2 problem, fix a clock whose black ticks lie among the even times. This includes infinitely many distinct periodic clocks, such as a single black every $2m$ ticks for each positive $m$. The following histories satisfy the complete western evolution and every black-time check. Both have infinite western support.

| R2 site | History A | History B |
| --- | --- | --- |
| $j=0$, the western neighbour | Always black | Black exactly at even times |
| $j\ge1$ | Black exactly at even $j$ | Black exactly at odd $j$ |

For A, site zero sees a white western input and is itself black, so it stays black for every driving clock. The remaining alternating row stays fixed. Its black-time check holds exactly when the driver has no consecutive black ticks.

For B, site one stays black and the alternating row from site one outward stays fixed. Site zero evolves by $b(t+1)=\neg(b(t)\lor w(t))$. The prescribed $b(t)$ alternates as required exactly when a black input never occurs at an odd time. Every black driver tick then has a black western neighbour and a white successor, as required by R2.

Thus for each chosen exterior depth $j\ge1$, at each time, some compatible history is white there. This directly refutes a proposed criterion that would force a predetermined exterior cell black for every compatible history. Proving that each compatible initial row contains arbitrarily distant black cells allows the depth to depend on the entire history. These two rows keep that possibility open. Neither row is a finite counterexample to R2.

The two stripe phases already occur in the sponsor's zero-wall theory. Its stationary solution and its absorption theorem for the opposite stripe describe the alternating-clock case. The declarations in `Rule30StripeWitnesses.lean` spell out the clock conditions for these exact histories in R2 coordinates and the resulting quantifier restriction. [Stationary stripe](https://github.com/WolframInstitute/Rule30PrizeKit/blob/9cf48d591785a51168f591c763de379ae7bb22b6/lean/Ruliology/CellularAutomata/Rule30ZeroBoundary.lean#L134-L162) · [Opposite stripe](https://github.com/WolframInstitute/Rule30PrizeKit/blob/9cf48d591785a51168f591c763de379ae7bb22b6/lean/Ruliology/CellularAutomata/Rule30ZeroBoundaryStripe.lean#L752-L768)
