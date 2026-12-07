# Order 32 joint prefix and exact energy certificates

The 24 cumulative whole-prefix cases under the original order-32 frontier have separate original-verifier receipts. The three latest cases are [2,1,4], [1,2,5] and [2,1,5]. Each contains 28! strict words. The first had eleven residual words. Ten passed an original six-block tangent and one was already certified at energy four. `terminals-2-1-4.json` gives the complete terminal evidence.

Run `node verify-new.cjs` to reproduce all 24 original computations and terminal checks. A comma-separated argument runs an individual prefix. Run `node energy-four/verify.cjs` and the two-shell verifier in `energy-four/energy-two/` for the supporting finite shells. Run `node trie-splice.cjs` to regenerate the 93-bin exact complement using the two combinatorial recurrences. The monotone analytical high-energy threshold is 186.

At energies at most 184, 436810966730122091 configurations are certified strict. There is one identity and 587937703412885750 remain open. Across all energies 8222838654177922229787859467114249 configurations are certified strict.
