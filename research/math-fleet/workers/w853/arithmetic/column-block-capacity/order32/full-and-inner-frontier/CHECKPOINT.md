# Order-32 checked frontier

All outer first distances 7 through 31 are strict. The original stock proofs, fitted energy duals, deterministic prefix replay recipes, remaining families and exact low-energy mass are recorded here. This is a partial order-32 comparison.

Run `node verify32.cjs`, `node verify-parcels.cjs`, `node verify-second-frontier.cjs`, `node verify-frontier.cjs`, `node verify-inner.cjs` and `node verify-recipes.cjs` for the mathematical certificates. `node verify-low.cjs` recomputes the disjoint bookkeeping and true low-energy frontier. The longer `node verify-recipes.cjs` recompiles each captured parcel and checks its byte commitment and verdict against its original stock run. For the separate 30 fitted integer duals run `node frank-wolfe-energy/verify.cjs --regenerate`.

This checkpoint has one equality and 944,888,395,225,668,650 low-energy permutations awaiting proof. The independently computed total number of permutations below the panel threshold is 1,024,748,670,143,007,842. All high-energy permutations are already strict by the existing reflection panel. The exact covered strict total is 8222838654177921872837167654331349. The full factorial-cylinder ledger, before applying the high-energy cutoff inside the unfinished cylinders, appears separately in the cold receipt.
