# Integer certificate for the 28th primorial

One residue class per prime through 107 covers a longest interval of 299 consecutive integers. Ziller and Morack published this value and its lower witness. The first vector from rank 28, converted to physical residue classes, covers every integer from 1 through 299 and spares 0 and 300. [Original remainder data](https://arxiv.org/src/1611.03310v2/anc/remainders.txt)

For the upper bound, a putative cover of 300 consecutive integers leaves 150 sites of the other parity after the row for 2. Their positions form an affine progression with difference two, so the choices of classes at each odd prime are independent of the parity indexing. The tree enumerates all 105 choices of residues for 3, 5 and 7. Each later branch either selects or excludes one class for a remaining prime. At a leaf the sum of the nonnegative integer site weights exceeds the sum, over available primes, of the largest weight covered by any permitted residue. The strict inequality rules out a cover.

| Root cases | Binary splits | Strict leaves | Maximum depth | Coefficient entries | Positive entries | Integer margins |
|---:|---:|---:|---:|---:|---:|---:|
| 105 | 848 | 953 | 9 | 57,438 | 57,282 | 1–318 |

The upper certificate has 198,990 bytes and SHA-256 `7432b61891f3104992986fca003b4c3445b33cfe9fad672d70a56ebe4e84aca4`. The numerical search supplied site weights. A separate program checked every integer inequality and all physical lower residues. A third replay can run in Python using the adjacent shared verifier.

```sh
python3 -I check.py
```

To generate the ordinary Lean proof modules, run `python3 -I check.py --generate /tmp/jacobsthal-107` with a fresh output directory. The generated `weighted-107/stock-replay.py` takes the pinned Lean executable through `--lean` and a fresh result directory through `--out`. The integer receipt records the finite arithmetic. The stock kernel run has a separate receipt.
