# A401119: exact classification research

The claimed target is the universal theorem in statements/oeis-a401119.lean, not a fixed-dimensional check. The three residue cases require exact orbit counts for every even n at least12. We have not proved or refuted that theorem.

## Proof architecture

1. Normalize the input difference for power maps by the field bijection x=a*y. The corresponding output is multiplied by a^d. This gives an exact equality of fiber cardinalities and removes the nonzero-input maximization from the canonical definition.
2. Prove the finite arithmetic orbit structure. Coprime exponents have n distinct translates. Orbits are equal or disjoint, so an orbit-stable finite set of reduced unit exponents has cardinality n times the number of orbits.
3. Prove Frobenius invariance of differential uniformity and modular-exponent invariance to establish stability of the exact admissible set.
4. Prove the inverse family is admissible in every even dimension; establish the known family counts and their distinctness in the applicable residue cases.
5. Resolve the actual missing classification: every admissible exponent must belong to those families, or produce a rigorously certified additional orbit contradicting a stated count. The previous steps alone do not prove this.

## Parallel artifacts and verification

FiberScaling.lean, Orbit.lean and OrbitCount.lean contain complete drafted helper arguments without proof holes. They await actual compilation. Separate diagnostic receipts will list exact source hashes, commands, exit statuses and axiom reports. Those receipts will describe helper verification only; the full OMA theorem remains unproved until its own unchanged official check succeeds.

The already-passed oeis-a141849 run established the hosted runtime. It is an existing canonical result credited to anmolspace and supplies no new mathematical credit here. Native SAT trust and inline quoted LRAT data do not satisfy the current submission rules; no validator or axiom policy will be changed.

## Prior work and nonduplication

The previous w10 n24 computation is preserved at the recovered commit in PLAN.json. It is finite computational support, not a full Lean result. Its stale legacy commit locator returned404. The research scout is recovering the exact artifacts and checking their relation to published finite classifications before claiming novelty. New experiments will target a concrete new hypothesis or dimension.

The live problem brief generated at07:18Z reported open and0agents. Bounded family searches returned no open PRs or submission-fork refs. PR70924 admitted the statement; PR140919 was closed without merging a proposed reduction. The canonical claim was applied and independently read back before any new proof work.
