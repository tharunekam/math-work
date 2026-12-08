# Integer certificate for the 29th primorial

One residue class per prime through 109 covers a longest interval of 311 consecutive integers. Ziller and Morack published this value and its lower witness. The first vector from rank 29, converted to physical residue classes, covers every integer from 1 through 311 and spares 0 and 312. [Original remainder data](https://arxiv.org/src/1611.03310v2/anc/remainders.txt)

For the upper bound, a putative cover of 312 consecutive integers leaves 156 sites of the other parity after the row for 2. Their positions form an affine progression with difference two, so the choices of classes at each odd prime are independent of the parity indexing. The tree enumerates all 105 choices of residues for 3, 5 and 7. Each later branch either selects or excludes one class for a remaining prime. At a leaf the sum of the nonnegative integer site weights exceeds the sum, over available primes, of the largest weight covered by any permitted residue. The strict inequality rules out a cover.

| Root cases | Binary splits | Strict leaves | Maximum depth | Coefficient entries | Positive entries | Integer margins |
|---:|---:|---:|---:|---:|---:|---:|
| 105 | 2,954 | 3,059 | 13 | 179,972 | 179,414 | 1–221 |

The upper certificate has 639,698 bytes and SHA-256 `04ddc4582724e22177c27d8eaf27c974594aca92cc3fa16ccbb70ed286cbe4d8`. The numerical search supplied site weights. A separate program checked every integer inequality and all physical lower residues. A separate BigInt implementation verified each leaf by accumulating buckets for every permitted residue. The adjacent Python verifier provides another reproducible check.

```sh
python3 -I check.py
```

To generate the ordinary Lean proof modules, run `python3 -I check.py --generate /tmp/jacobsthal-109` with a fresh output directory. The generated `weighted-109/stock-replay.py` takes the pinned Lean executable through `--lean` and a fresh result directory through `--out`. The integer receipt records the finite arithmetic. The stock kernel run has a separate receipt.
