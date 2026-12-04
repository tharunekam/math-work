# Weighted conservation for a signed counter ledger

The two proposed lemmas cover half and full adders with natural-number weights. Each gate contributes its weighted input occurrences on one side and its weighted output sum plus two copies of its carry on the other. Clauses satisfied by an assignment establish conservation at every gate. A permutation of the signed occurrences connects the two internal totals to the boundary and terminal sums, giving equality for that assignment.

The public declarations are `Packing35.CounterLedgerConservationReview.gates_conserve` and `Packing35.CounterLedgerConservationReview.incidence_conserves`. Each concrete network application still needs its incidence permutation and an exact connection to the saved clauses.

The request recompiles the five Signed dependency modules from run 47267141299 and requires all six modules and 56 distinct allowed-axiom reports. The module imports SignedGateAssembly35Review. The generic source and its four private supporting lemmas await elaboration. Successful q0 run 47299422591 supplies the runtime baseline. The new module has 300 seconds within a shared 1,320-second source budget. The independent audit has a 180-second reserve. The compilation container has two CPUs, 6 GiB of memory and disabled networking.

From the workspace, `python3 -B hosted-lean-counter-ledger-v1/review/static_check.py --check-manifest` checks the packet, the prior source and receipt bindings, the runtime changes and the complete audit inventory. A genuine hosted run supplies the kernel result. Full target acceptance, an official verdict and publication remain separate.
