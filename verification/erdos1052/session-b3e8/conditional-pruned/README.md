# Corrected pruned conditional H3 prefix

Session: `sess-20261214-0606-b3e8`.

This is a separate source variant with its own pending strict compilation, kernel replay, and exact original contracts. It neither inherits another variant's verification result nor supplies the 922 concrete row closures. It does not declare `OMA.solution`.

## Corrected source selection

The candidate is 465,215 bytes, saving 20,408 bytes by removing 40 declarations from the 485,623-byte factored prefix. Combined with the earlier reversible numeric factoring, this saves 32,580 bytes against the original 497,795-byte prefix and leaves 59,073 bytes below 512 KiB.

The initial 65-declaration proposal is not valid as a source-removal basis. It used the graph's filtered `relevant_constants` field, which excluded public `OrdinaryProduct` names. The complete `reachable_constants` lists restore eight necessary declarations. A generated auxiliary can also be reachable while its parent theorem's full source still needs helpers absent from that auxiliary's kernel dependency closure. The corrected selector therefore retains source parents reached through descendants, explicitly retains `row_counts` for the independent contract, and computes a conservative fixed point of references from every retained source declaration and surrounding command. Every identifier component counts against all same-leaf declarations, so ambiguity retains source.

The graph comes from the accepted `PureNumericDefault` plus semantic tail and bridge environment. The original single-file prefix differs in seven numeric proof bodies. Graph reachability is supporting evidence; actual elaboration and kernel replay of this exact candidate remain required.

Private names are normalized only for the three exact source modules, retaining their original namespaces and generated descendants. All 24 factored certificate-list bodies, original row lists, the original `row_counts` declaration, and the full `registered_of_rows` theorem remain unchanged. The byte-indexed removal manifest reconstructs the complete factored source exactly; the base generator's arithmetic inverse then reconstructs the original source exactly.

## Isolated verification

The workflow is `.github/workflows/e1052-conditional-pruned-b3e8.yml`. Its push trigger covers only this workflow and the exact owned source, selector, manifests, contract, and driver paths. It pins the base generator, source parser, and authenticated complete graph at `d879b5e3fc4b4968a7e7a5468568ad4f408fdcca`, as well as all original, numeric, canonical, formal-conjectures, Mathlib, and compiler inputs.

It regenerates the factored base and exact corrected pruning, independently reverses the byte delta, and independently constructs the 177,670-byte original-literal contract. Only this fresh pruned prefix and its contract enter the module directory. It then performs two warning-strict, synchronous, one-thread compiles and two separate kernel replays, each bounded to 1,200 seconds. The documented no-`-M` Mathlib policy remains unchanged. All five prefix and 27 contract axiom reports must use only standard allowed axioms.

The 27 contract theorems check the exact conditional H3 type, complete original `RowsClosed` definition, 849/73 row counts, and all 24 literal equalities covering 922 values. Whole-list `decide +kernel` runtime remains an actual hosted gate, with no timeout or memory acceptance shortcut.

## Evidence and scope

All real commands, raw streams, actual exits, resources, source bindings, native import objects, and incremental module hashes are archived. Numbered bounded text chunks carry every selected raw stream, exact file hashes, and whole-envelope hashes through authenticated logs. This variant uses `H3_PRUNED_CONDITIONAL_EVIDENCE_INDEX_JSON=` and `H3_PRUNED_CONDITIONAL_EVIDENCE_CHUNK_JSON=` markers.

Only a successful run of this exact variant may report `PRUNED_CONDITIONAL_PREFIX_VERIFIED`. Every status retains `full_H3_proof: false`, `concrete_row_closures_supplied: 0`, and `stock_verdict: null`.

The selector, its independent byte inverse, Python syntax, package byte bindings, and exact contract reconstruction have passed source-only checks. No Lean job was started locally during this preparation.

The contract includes a real module docstring after its import. This repairs the concrete documentation-linter failure observed in the base variant without changing any theorem, proof, audit, linter setting, strict compile option, kernel gate, or resource bound.
