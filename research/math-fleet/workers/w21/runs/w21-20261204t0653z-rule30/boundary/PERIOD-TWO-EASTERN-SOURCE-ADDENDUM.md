# Earlier near-square theorem

The sponsor source Rule30ClockNearSquares proves a stronger repetition
bound than the elementary bound in PERIOD-TWO-EASTERN-AUDIT.md. Its
theorem_A3 uses an eventually black moving left diagonal to shorten the
upper bound on a repeated two-column block. For an alternating center
and visible eastern bits, corollary_F excludes repeats at unbounded
separations with lengths at least the later start index minus a fixed
constant. The elementary test in the earlier note requires unbounded
positive excess of the length over the later start.

The formal source uses the white-at-even clock after normalization.
A one-tick phase shift gives the black-first convention of the earlier
note. The finite echo of length 145 remains a finite observation. To
apply corollary_F for a general finite eastern starting row one still
needs the corresponding long repeats at unbounded separations.

Source: WolframInstitute/Rule30PrizeKit at
9cf48d591785a51168f591c763de379ae7bb22b6,
lean/Ruliology/CellularAutomata/Rule30ClockNearSquares.lean, Git blob
8c2af927fc1688afc0c35716bdaf06ea4b6d8c16.
