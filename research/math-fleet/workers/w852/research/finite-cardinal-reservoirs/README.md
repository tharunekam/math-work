# Finite families of reservoirs at arbitrary infinite cardinals

Target: every rayless graph has an independent set meeting each member of a finite family in at least κ points whenever all members contain at least κ points. The target includes singular κ and uses only ZFC.

Embed κ × ℕ independently in each reservoir. Within each index slice, use finite simultaneous hitting of infinite sets to choose a tuple with no internal edges. The projections for each fixed reservoir are injective across slices. On the κ indices, join two when there is a cross-edge between the corresponding tuples. An infinite clique would contradict the previously proved finite-shape joint-independence theorem. Apply the Erdős–Dushnik–Miller relation κ → (κ, ω)² to retain κ pairwise compatible tuples. Their union gives the required intersections.

The prerequisites and both candidate proofs are explicit. The initial local attempt to compile IndependentTupleSlices exited on signal 9 with no Lean diagnostic. Kernel acceptance of these two sources is pending. Neither source contains a proof placeholder.
