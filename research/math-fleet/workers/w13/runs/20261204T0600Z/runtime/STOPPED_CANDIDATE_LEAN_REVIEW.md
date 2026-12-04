# Independent review: stopped candidate Lean certificate

**PASS: exact single-endpoint theorem and general factor-155 rule.**
Reviewer: `/root/local_toolchain`. No compilation was repeated.

| Artifact | SHA-256 |
| --- | --- |
| `analysis/StoppedCandidateCertificate.lean` | `108557fbd72555f05d188754efa81e5b611176617faa904cc49da61065a61e8a` |
| `analysis/StoppedCandidateCertificate.receipt.json` | `ef068d90d5cbf58c55a16f03ef6036ec9f0eaa248528d92244a6625c4452269e` |
| Adjacent stdout | `1f38e707e89bc1cf7bba4d58fe321bdf8ff9afe4a25f1915242b91a937dd86a8` |
| Adjacent stderr | `398821b37942ace11e06404c471c2caccf967f01ce609a08972eb2556b20ab64` |
| Separate integer certificate | `643ec65368cb097118898cd31e89a78aebfc5948904741c14c2a380347cafe04` |

The receipt's source digest matches the exact current file. Its embedded
stdout and stderr equal the adjacent raw log bytes. It records exit 0 in
29.866472564994183 seconds, unchanged source, strict auto-implicit flags,
Lean 4.33.1 at `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, Formal
Conjectures at `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, and Mathlib
at `0df444a360eaa60ab8c11dca51a86af692955474`. The only stderr line is
the wrapper's pinned-dependency notice. Both named axiom reports contain
only `propext`, `Classical.choice`, and `Quot.sound`.

The copied adapter and certificate proof prefix matches the already checked
`lean/ShiftCertificate.lean`. In particular, `Good n` is the exact
supremum inequality over `Fin n`; its shift equivalence has no weakened
hypotheses. The source introduces no new axiom, `sorry`, or `admit`.

`W13Erdos647.not_good_of_five_shift_155` assumes exactly `155²<n−5` and
`155 ∣ n−5` and concludes `¬Good n`. Its size hypothesis ensures this
natural subtraction is positive and k=5 is within the endpoint. The
four distinct seeds {1,5,31,155} all divide n−5, all are at most 155,
and complementary pairing supplies at least eight distinct divisors.
This exceeds the exact k+2 budget of seven. No primality assumptions
occur.

`W13Erdos647.stopped_candidate_not_good` concludes exactly
`¬Good 1000000000067669741059920`, with no hypotheses. Both concrete
arithmetic side conditions are discharged by kernel-reduced `decide`.
The integer follow-up's n and t match the unique unresolved record in
frozen chunk 010; independent direct arithmetic confirms the same strict
bound, factor, and eight-divisor violation. The formal proof does not
consume any search output or probable-prime assertion.

This certifies one endpoint and the displayed general sufficient criterion.
It does not certify the whole computational interval, settle the global
existence question, or qualify as an upstream root proof.
