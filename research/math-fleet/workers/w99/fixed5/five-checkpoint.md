# Exponent-seven branch at anchor 5

Starting from the W43 fixed support [5, 23, 137, 547] at lower bound 3, the exact-integer search visits 17,983 states and ends with an empty frontier. There are 8,177 leaves. The deepest path adjoins 35 primes. The ordered trace hashes compact JSON lines [N,X,U,V,children], including the newline, with SHA-256 b6f235045cca52398b4b8253af53527ec3cd7ab8e1f2b4d59a034e188a8260f9. The binary file stores preorder cutoff differences in unsigned little-endian base 128. The report records a cross-check of the first 150 states with the slower inherited exact evaluator.

For reproduction, take the generator/ and search_acceleration/ directories from W43 commit 95984cf19e2e7654163d313ff5c97a2a0fbfc29e under research/math-fleet/workers/w43/runs/20261204T2012Z-erdos1052-e7. Place run_five.py beside those directories and five_window.py in search_acceleration/, then run python3 run_five.py --output fixed5 --check 150. This uses full three-adic capacity and no High-case seed reservation. The inherited residue weights and path bounds derive from W43's adaptation of @nocluetoday's original exponent-five construction.

The global search model has no complete fixed-case Lean soundness bridge yet. The raw cutoff tape is research evidence. The kernel certificate obligation for this anchor and the exact H2 theorem remain open.
