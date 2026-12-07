# Pinned check of 288 actual learned clauses

The staged compact-index proof checks the first 288 resolution derivations, in three chunks of 96. Its final masks are those from the separately regenerated LRAT file at original output ID 19,945. Lean 4.33.1 accepted the prefix and printed only propext and Quot.sound. The run took 125.62 seconds of wall time while the parent build was running. It emitted exponentiation threshold warnings recorded in the complete log.

The original single-equality submission with SHA-256 446ba0bbe05e5b2c640f5dcc0a3ad503525413645758997bdcce5fe642905c9c reached the stock checker on upstream c9e499348f293a46a04f8d76c677b780306c2cf3. Its first run exhausted the prerequisite-build allowance. After the unchanged six-parent chain and all dependencies built, the unchanged submission was terminated with exit 143. That version is ineligible for publication.

The independent Mathlib LRAT route is included as a second verification path. The checked small case derives its contradiction with only propext and Quot.sound. The production name probe succeeded against the real imported target. The full refutation is being checked separately. A production proof requires an accepted stock verdict.
