# Height-five extension to dimension fourteen

The six fixed finite gates in `height5-improvement-receipt.json` have all
been replayed using exact integer arithmetic. With the original height-five
dimension-19 tail unchanged, the same archived transfer and bin-dual proof
gives sufficient rooms

| Dimension | Sufficient room divided by B |
| --- | --- |
| 13 | 35741037/32768000 |
| 14 | 31585037/32768000 |
| 15 | 29507037/32768000 |
| 16 | 27444037/32768000 |
| 17 | 26412537/32768000 |
| 18 | 25384787/32768000 |

The dimension-18 gate is reused from the immutable earlier table. The other
five are new exact gates. In particular, the corridor costs less than B at
every dimension at least fourteen; dimension thirteen costs less than 1.091B.

The mathematical hypotheses, arbitrary phase, anchored fractional transfer,
and lower-height inputs are the same as the archived
`HEIGHT_FIVE_CORRIDOR.md` at commit
`0c85459471dfc82f508c9618e60c389e7eba0c18`. The stage charge is
(W+14)/2^s, followed by the maximum of its mask reserve, the next dimension's
room, Γ4(s), and Γ3(s−1). The new exact residual alphabet uses carried
normal forms; this equals the archived sums-of-at-most-four-power alphabet.

Run `python verify_height5_improvement.py`. This is a paper proof with
executable arithmetic, not a Lean root solution.
