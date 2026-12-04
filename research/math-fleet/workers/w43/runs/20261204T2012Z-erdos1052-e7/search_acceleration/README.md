# Reusing the candidate list within one search state

For a fixed list of known primes, the shifted-prime product, the open primes, the remaining factor-of-three budget, and the compositeness test all stay fixed during cutoff selection. The rough ceiling bounds every cutoff that the frozen binary search tests. The search enumerates candidates up to sixteen times the rounded ceiling once and uses sorted slices for subsequent tests. Open-prime divisibility and the exact rational residue weights can then be reused across these tests. Both the cutoff and candidate order still feed the existing proof checker.

The paired 2,176-state comparison produced the same outputs as the archived search. On that run the original quantized-grid implementation took 7.213 seconds and the new implementation took 0.943 seconds. The larger replay checked all 99,977 closed states from the frozen 100,000-node snapshot. It reproduced every cutoff, window end and ordered child label in 41.130 seconds. Both child extraction methods agreed at every state. The ordered output SHA256 is 24f79423f03633bdfef21b12872a245968a6f7b3ea6a45986a5367cf77d0c7a4. The receipts include source and input hashes.

This is an untrusted certificate generator. Fresh nodes still require Lean replay. The snapshot has 23 pending ancestor frames. Only the frozen global modulus-1155 High configuration was compared.
