# The matching disks at ranks thirteen and fourteen

The [unit-circle argument](UNIT_CIRCLE_PROOF.md) proves that the normalized matching numerator has no zero in the entire closed unit disk for every real pair of feasible board dimensions at either rank. For integer boards, the original matching integral is therefore nonzero on its full open catalog disk. The result at one rank does not assume the result at the previous rank.

| Rank | Determining board evaluations of entire numerator | Strict angular coefficients | Strict coefficients at the exceptional circle point | Separate anchor checks |
|---:|---:|---:|---:|---:|
| 13 | 21,945 | 1,922,622 | 6,241 | 316 direct recurrence values and 316 strictly positive Routh pivots |
| 14 | 28,680 | 3,047,499 | 8,464 | 368 direct recurrence values and 368 strictly positive Routh pivots |

[Rank 13 integer output](RANK13_UNIT_CERTIFICATE.txt) · [Rank 13 independent check](INDEPENDENT_13.json) · [Rank 14 integer output](RANK14_UNIT_CERTIFICATE.txt) · [Rank 14 independent check](INDEPENDENT_14.json). All inequalities in the executable certificate are checked by arbitrary-precision integer comparisons. The direct recurrence check uses rational arithmetic. These are mathematical certificates, not Lean receipts. Reproduce with `./uniform_rank 13`, `./uniform_rank 14` and `python independent_anchors.py 13 14`, after compiling the two checkers following the source instructions.
