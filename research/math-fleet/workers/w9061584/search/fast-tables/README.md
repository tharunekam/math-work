# W9061584 finite-table verification

The strong prime-table membership certificate uses the exact identity `7001! = ∏ p_i^e_i` for all 901 entries of the worker’s prime table. The product has 79,334 bits. Its lowercase hexadecimal representation, with no prefix or newline, hashes to `109ecdf096c33950cd60575d351f6c23925f48afa5733e6aeeba2d12827998ed`. The left-hand balanced interval-product lemma is due to the catalog worker. The exponent table is an untrusted witness checked by equality in Lean.

Begin with the complete 84-witness, packed-prime, 16-prime-stride project using `search/build-accelerated.py`. Each command below takes a *fresh disposable source directory* containing `Evaluator.lean`, `PrimeTable.lean`, and the other W9061584 modules. The optional generators update that directory in place.

1. Run `python3 quick-table.py /tmp/project/W9061584` to change the primality checks and install binary interval joins instead of long case dispatchers.
2. Copy `BalancedFactorial.lean` and `FactorialTable.lean` into the source directory, then run `python3 factorial-coverage.py /tmp/project/W9061584`. The distributable FactorialTable is the split kernel-verified version. To regenerate it, copy `FactorialTable.lean.in` over `FactorialTable.lean` in the disposable directory and run `python3 shard-factorial.py /tmp/project/W9061584/FactorialTable.lean`. The public index and barrier theorems remain available. Run `python3 check-factorial.py /tmp/project/W9061584` for a second, standard-library reconstruction from both literal Lean sources.
3. Optionally run `python3 cache-floor.py /tmp/project/W9061584`. This stores 448 product pairs and checks their equality with the original implementation. Across the exact enumeration, these cells account for 1,159,609 of the original 1,274,942 per-prime multiplications.
4. The independent `low-product.py` extension can be applied to the ordinary expanded backend. It rejects a remaining cofactor when it shares a prime below the registered lower bound. The semantic bridge uses `TailFactors.small_prime_free`. An independent integer replay recorded 35,521 exclusions among 58,004 congruence candidates. This generator deliberately checks its expected source shape before each scoped rewrite.

The research replay counts are in `profile.json`. Every optional backend requires its own native compilation. A stock verdict must identify the exact final one-file submission and prerequisite.

The native runner verified the sharded factorial equality in 26.61 seconds wall (13.50 user). PrimeTableData, PrimeTableBlocks, and PrimeTable also compiled, in 13.14, 16.09, and 13.62 seconds wall respectively. These times describe the modular research run. The final canonical one-file checker additionally evaluates the numerical search.
