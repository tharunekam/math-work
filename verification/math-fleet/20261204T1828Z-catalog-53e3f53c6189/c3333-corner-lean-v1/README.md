# Constructive northwest cap-three counter

The actual local Lean check accepted all 13 reports in `CounterCap3Review.lean` in 9.230966 seconds. The module imports only the required finite-set and CNF libraries. It copies the six general prefix-count proof bodies from the previously accepted Sinz source into private helpers and checks them again. No complete A214294 result is asserted.

Given any assignment whose 289 hole bits represent a finite set H of cardinality at most three, `dimacs_hole_assignment_extends` installs the 867 prefix-threshold bits and satisfies all 2,017 ordered counter clauses. It preserves every variable outside IDs 1442–2308, including all physical tile bits and the hole bits 1153–1441.

`CounterCap3SavedReview.lean` freezes the literal rows 53841–55857 of the original standalone catalog CNF. It requests a kernel equality between those rows and the generated counter clauses, then transfers the extension theorem to the saved formula. Its five reports are **pending**: the local build failed for lack of disk space before Lean could start. The source is exactly the previously generated 77,174-byte source, recovered from the pinned archive with matching SHA256.

An executor reset removed the workspace mounts immediately afterward. The accepted source and stdout were recovered and independently rehashed to their original successful-receipt values. All receipt fields are the actual printed local result. See RECOVERY-PROVENANCE.json for the reserialization distinction and the unavailable compiled object. The source and receipt are preserved for a new hosted check; recovery itself is not a fresh Lean execution.

The original CNF is SHA256 `7d5c1d906c5c7a182821534c47fc328ffa2ba27d4eaa4f2d187df9b41cf47839`. The counter slice is SHA256 `1f0827e83996f621224e97c4aaba8ee907f0245f1a98a6b0e8cc929349926a15`. The included generator verifies the whole CNF before extracting the rows. The physical incidence clauses, catalog blockers and the refutation require their own Lean connections.
