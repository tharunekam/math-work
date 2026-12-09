# Upper-cap search with unrestricted physical routing

any_circuit_search.py searches every physical routing permitted by the fixed bridge slots. It retains Q, the specified motif/core, its translation s, one high sink z, all high directed degrees and exact symbolic pole neutrality. It includes every residual high-to-high arc that joins distinct fixed chains, then applies the exact modular support filter. The search contains no source colors, rank variables, archived-map selectors or port-pair admissibility screen.

## The five actual paths

In the standard six-port notation the source at index 1 is the outgoing half of low4 and the exit at index 2 is its incoming half. The model adds the compulsory link from exit 2 to source 1 before fixed-chain contraction. This link expresses the identity of the physical vertex 4. It consumes no rational charge and is omitted from the physical edge certificate. The five surviving source indices are [0,2,3,4,5] and the five exit indices are [0,1,3,4,5]. All five source chains are distinct; the same holds on the exit shore. A single chain may already contain both a source and an exit.

The global circuit contains all supported real HH arcs and one freely selectable virtual link for every exit-to-source chain pair with distinct endpoints. The virtual choices are independent Booleans. Neither a real nor a virtual loop may skip a chain. Each exit component has no usable outgoing real edge, and each source component has no usable incoming real edge. The spanning circuit therefore selects exactly five virtual edges, one at each shore. Deleting those five edges gives five paths covering every contracted chain. Conversely, for any such five real paths, order the paths cyclically and connect each exit to the following source. This always uses five admissible non-loop virtual edges, including when a path already consists of one contracted chain. Thus free virtual closure imposes no restriction on physical routing. A detached real cycle cannot share the global circuit.

## What the output establishes

The search stops at the first solver incumbent. It saves the raw encoded real edges without virtual links, checks all high and low directed degrees and recomputes symbolic residues exactly, then cuts apart low4 and traces the original six upper ports with the independent checker. A cap with U[1]=2 would contain a physical cycle through low4 and is rejected. Otherwise the five-source wiring follows U, continuing from source 1 whenever a path reaches exit 2.

The exact physical candidate including U is committed to the local .upper.json output before consulting the archived 30-map family. If U lies outside that family, the receipt records PHYSICAL_UPPER_CAP_OUTSIDE_ARCHIVED_30 with exact_upper_verified=true and cap_full_replay=false. The candidate remains useful for lower-forest construction. If U belongs to the archive, the separate replay checks all 48 complete base permutations and their exact zero costs, retaining the full .replay.json. A failure during that second stage preserves the independently verified .upper.json and records the error. full_problem_solved remains false in both cases.

## Execution and controls

The adapter uses OR-Tools 9.15.6755 and the dependencies of the compact cap model. The original motif is the default; --core-id accepts 0 through 5. Receipts include source and engine hashes, a hash of the serialized model, solver status and timing, and separate flags for an incumbent, a verified physical cap, archive membership and 48-case replay. Use a fresh output prefix for every real solve.

```bash
python cap-search/check_any_circuit.py
python cap-search/any_circuit_search.py 90 0 10 --build-only --output cap-search/any-results/C90-s0-z10-build
```

The control enumerates the 720 six-port permutations. Exactly 600 avoid U[1]=2, projecting five-to-one onto all 120 five-port wirings. The 30 archived permutations cover six physical wirings. A toy outside those six accepts a completed one-chain path and rejects a detached cycle. A separate temporary persistence control stubs only the physical verification return, checks that an out-of-menu result is retained, and deletes its simulated output. These controls do not produce a real physical cap. A solver status of INFEASIBLE or UNKNOWN remains a diagnostic result.
