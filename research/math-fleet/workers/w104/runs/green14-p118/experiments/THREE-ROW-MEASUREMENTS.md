# Three simultaneously witnessed progressions

Lean accepted both generic three-row laws without axioms. If every unhit row has a red witness, three such rows supply a simultaneous triple of witnesses. Excluding all triples contradicts their existence. If declaring a given point red excludes all triples, the point is blue. The native checker explicitly checks incompatibility graph edges and the arithmetic progression completed by each pair of witnesses. Exhaustive comparison over 720 row systems, all 184,320 colorings of the eight-point boards, and 10,834 satisfying models found zero incorrect deductions.

The fifteen matched original 218-point benchmarks gave 6,851 leaves for the earlier pair rule and 6,852 with the three-row rule. It inferred 886 extra blue positions and one direct node contradiction. Changes in the branch order increased the total leaf count by one. This pilot gives no numerical reason to spend full-board runtime on this rule with the tested row selection.

The native pair-only survey separately completed 507 of 924 original boards, with 664,643 leaves. Its remaining numerical run and the Lean proofs for the remaining originals are ongoing.

RoutedPlanes.lean independently proves that binary selection masks repeated over arbitrary board rows have precisely their claimed bits in every lane. Lean accepted both the replication lemma and the general route-plane theorem. The compressed arithmetic-progression propagator can therefore construct a concrete lane selector for every variable pivot. Full H2 and its official upstream submission remain open.
