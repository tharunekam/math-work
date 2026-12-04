# Independent root review of the mixed-phase recurrence

Reviewed `MIXED_PHASE_DESCENT.md` at SHA-256 `dc1782f76179c1548d5ab3b52abaf8669641251328cf95c4da6cfb1286edce1d` and `check_phase_recurrence.py` at SHA-256 `0aa1bad594d4118c27a1381634f843893b8638dbe772d3e56398814cc8a71425`. The root did not author these files. The independent replay exited zero and reproduced the author's output byte for byte; its complete command, stdout, source hashes and scope are in `phase-root-replay.json`.

## Mathematical checks

Division of a nonnegative free root into its digit and quotient gives the displayed two-variable theta identity exactly. The mixed recurrence preserves every representation because each actual tower value and free root has a unique residue at each refinement. The bucket minima and least root residues are lower bounds on the true nonnegative cost. At a modulus larger than the square root of the input, the terminal test checks the remaining integer equality; congruence alone is not used as an equality. Unique factorization makes each tower value correspond to one exponent pair, so the count agrees with the registered ordered sextuples.

For a unit target there are four norm pairs modulo 3 and four modulo 5. At least one coordinate is a unit at each prime. The one nontrivial linear digit equation therefore has exactly that prime's number of solutions, giving precisely `16M/15` at `M=3^e5^f` with positive `e,f`. On the stated progression, the claimed unit conditions follow directly from the restricted square supports. These unpruned counts imply no small-root intersection.

For the independence of the binary unit sections, a chosen section is made a genuine norm, and each other section gets a distinct inert prime with valuation exactly one. The difference between the section indices is nonzero at that prime. A unit norm can be lifted to the required residue modulo its square, and coordinatewise CRT preserves all previous conditions. Evaluation at the resulting nonnegative index isolates the chosen sequence with a positive entry. This proves linear independence, and only the stated conclusion about finite-dimensional linear recurrences for these isolated sequences follows.

The analogous bounded-offset construction uses a different prime for each competing numerical offset. The desired offset is coprime to 15; this permits the prescribed zero input digits modulo `3^e5^f`. The free roots have residues 1 and 2 modulo 8, so the actual represented input is 7 modulo 8. The blockers exclude every other compatible offset through the bound, while other dyadic shapes are impossible modulo 8. Positive translates make the residuals positive. The sizes are comparable to the square of the mixed modulus with constants depending on the fixed offset bound. The conclusion does not constrain a rule that also reads the higher digits or tries larger offsets.

Finally, when `M > 2n`, the norm of any point in the indicated central box is less than `M`, as is the nonnegative residual. Equality of their residues is then equality of integers. Every original witness lies in that box, and signs can be removed. This is an exact reformulation. Establishing that at least one allowed modular circle meets the box is still the unproved part of the full conjecture.

## Verification scope

The replay compared both digit orders against direct counts for every input from 0 through 600, checked 264 unit residue classes, verified eight distinct prescribed winning offsets on common low input digits, and reproduced the 16,666 represented progression members in the stated finite range. It is not a Lean check, a proof for all progression members, an extension of the published exhaustive range for the full conjecture, or an upstream acceptance.
