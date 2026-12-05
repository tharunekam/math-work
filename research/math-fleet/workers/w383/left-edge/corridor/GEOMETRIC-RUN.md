# A finite proportional bound on both center colors, with an all-age continuation

Let a monochromatic run of length n in the single-seed Rule 30 center begin at age a. For every a ≥ 4 the finite certificate and previously kernel-checked marker lemmas imply
```
n + min(ceil(49*a/100), 249999987) ≤ a.
```
In particular 100n ≤ 51a for every 4 ≤ a ≤ 510204055. At every a ≥ 501066836 the respective all-future fixed deficits are 249999987 for white and 249999994 for black. The proportional conclusion has only the stated finite range. The full density problem remains open.

The finite computation starts with the actual low 87868 bits at times 117324 through 117355. That register closes exactly after 32 steps. In phases numbered relative to 117324, columns 87866 and 87867 have temporal words 0 and 217903875. Assume the preceding two 32-bit words A,B have already settled by age S and B is nonzero. The equation for the next periodic word C is, at every phase,
```
C(t+1) = A(t) XOR (B(t) OR C(t)).
```
At a black phase of B this resets C independently of its previous bit. The periodic solution is unique. The script constructs it by five parallel compositions of the unary Boolean updates, then tests all 32 equations on the resulting word in one exact bitwise equality. Let s be the least phase time at or after S with B(s)=1. Both the actual and proposed next column have the same bit at s+1, and induction gives equality thereafter. We may take s+1 as the new settlement age. This argument uses neither random phases nor an assumed front speed.

No all-zero driver occurs in this replay through offset 250000000. The script samples 801 geometrically spaced offsets and retains two gap-two markers in every temporal phase. At checkpoint j with guaranteed settlement time S, each phase supplies two increasing offsets i,h with cell(i)=0, cell(i+2)=1, cell(h)=0, cell(h+2)=1. A 128-column buffer suffices at every tested checkpoint. Every retained offset is at most S−2. The exact finite check verifies 100 times the least second-largest marker of the current checkpoint is at least 49 times the next settlement time. Therefore the archived white_two_marks and black_one_mark inequalities give 100n ≤ 51a throughout every intervening age interval. At the final checkpoint, fixed markers persist for all future ages. The earlier actual center prefix is checked directly by closing every run beginning before 117324. Only ages 0, 1, 3 violate the displayed proportional inequality.

Wolfram already reports period 32 at offset 87867 and no period 64 before 2107985255, and published a billion actual center bits. This computation uses the period-32 boundary to obtain quantitative single-run bounds from certified reset times and persistent markers. It is an independently replayable finite calculation plus the existing Lean geometry. The large numerical recurrence has no Lean kernel receipt.

* Wolfram, A New Kind of Science, p. 871: https://www.wolframscience.com/nks/notes-2-1--rule-30/
* Wolfram Data Repository: https://datarepository.wolframcloud.com/resources/A-Billion-Bits-of-the-Center-Column-of-the-Rule-30-Cellular-Automaton
* Lean geometry: ../TwoJumpMarks.lean and ../../receipts/TwoJumpMarks.local.json.
