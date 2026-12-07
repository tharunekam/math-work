# One global circuit for the 30-map upper-cap search

circuit_search.py replaces the individual rank inequalities in the archived 30-map model with one OR-Tools AddCircuit constraint. It reuses the pinned candidate generator, compact exact charge equations, integer conversion and independent cap replay. All original variables retain their positions. The rank variables become unused during search and are populated independently from an incumbent's real paths for the final audit.

For each real candidate arc from chain a to chain b, the original binary variable selects the circuit edge a→b. The six colors and the original map selectors still constrain those real edges. For a selected map U, the exit of real path i has index U(i). Its virtual edge leads from exit U(i) to source i+1 modulo 6. There are six such edges for every eligible map. All six use that map's selector as their common literal. Distinct map selectors may guard parallel virtual edges. One-hot selection allows exactly one set of six virtual edges. Virtual links do not impose any color equality.

**From a cap to a circuit.** The six real paths cover every contracted chain, allowing a path consisting of a single chain. Visiting the paths in source order and following the virtual links gives one directed cycle covering all chains. A virtual self-loop would require exit U(i) and source i+1 to occupy the same already-fixed chain. Eligibility would then force U(i+1)=U(i), contrary to bijectivity. Real self-loops are already excluded during preprocessing. Each chain appears in the circuit input, and there are no selectable self-loops that could omit a chain.

**From a circuit to a cap.** AddCircuit requires a single directed cycle through every chain. Removing the six selected virtual edges leaves six directed paths, starting at the six sources and ending at the six exits. Single-chain paths are allowed when two virtual edges meet at a chain. Source colors, the selected exit colors and the real-arc color equalities assign source i to exit U(i). A separate real cycle would violate the single spanning circuit. If a chain has no permitted incident edge, the implementation registers its node using an always-false non-loop edge so the solver cannot silently omit it.

The adapter checks the exact three-term coefficients and bounds of every removed row, and requires one removed row per real directed arc. It independently derives the chain order from the same fixed bulk, motif and sink. All other rows remain intact. For any incumbent, the adapter walks only real arcs, rejects repeated or uncovered nodes, and reconstructs ranks beginning at zero on each path. Every original linear inequality, including each removed rank inequality, is then checked in Python integer arithmetic. The ordinary positive-candidate gate reconstructs U and validates the symbolic pole identities, complete directed degrees, 48 full permutations and exact zero cost.

The CLI accepts C, translation and sink followed by --core-id, --seconds, --workers, --seed, --output and --build-only as in cpsat_search.py. Use a fresh output prefix for a new solve. For example:

```bash
python cap-search/check_circuit_model.py
python cap-search/circuit_search.py 90 4 0 --core-id 0 --build-only --output cap-search/circuit-results/C90-core0-s4-z0-build
```

The build-only control compares every retained linear protobuf row and the complete multiset of circuit edges and literals against the original C70 and C90 inputs. A separate fourteen-node toy permits two maps with shared virtual arcs. Its complete nonidentity routing is accepted, and both a detached two-cycle and an incompatible selector are rejected. Only the toy invokes a solver during these controls. A production solver reporting INFEASIBLE supplies a diagnostic result. This adapter outputs no formal exclusion certificate or full-target theorem.
