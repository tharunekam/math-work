# Dimension 28: three orbits, with separate formal and finite evidence

**Result: a(28)=3.** The lower bound is a general theorem checked by Lean. The upper bound is a complete, independently replayed finite computation in an explicit field of size 2^28. No Lean proof of the upper bound or of the equality is asserted. Nor does this finite case establish the all-even-dimension target.

## Formal lower bound

In namespace `MathFleet.W23.A401119`, the checked declaration `three_le_a_of_mod_eight_four` states that 12 ≤ n and n % 8 = 4 imply 3 ≤ a(n). Taking n=28 satisfies both hypotheses. The same source has `three_le_a_bracken` for n=4k, odd k≥3, and `diffUnif_bl_eq_four` for the positive exponent. The immutable source blob of module Inverse45 is `89421db732c519470ad5e561ac099100e27cfc65` at commit `57edb8391edf3ef1452fea050eb6864de7f8ea28`.

[Run 19 job and its axiom reports](https://github.com/tharunekam/math-work/actions/runs/47301429100/job/144935051528) contain these successful declarations. A separate Gold-helper module failed in that job; the job as a whole is not described as a passing build. The provenance manifest records the individual evidence.

For k=7, the corresponding exponent is d=2^14+2^7+1=16,513. Its inverse e=179,661,397 satisfies d*e=1+11,052*(2^28-1). Their Frobenius minima are 16,513 and 44,915,381, obtained by 0 and 19 doublings, respectively. The ordinary inverse exponent 2^28-2 has Frobenius minimum 134,217,727, obtained by 27 doublings. The three binary weights 3,15,27 differ, so the three orbits are distinct. Each contains 28 unit exponents. The association script records all 84 and directly verifies a four-input fiber at b=1 for each representative. No full positive histogram was needed or run.

The mathematical positive family is also [Bracken and Leander, Theorem 1](https://mural.maynoothuniversity.ie/id/eprint/2635/1/CB_Nonlinear.pdf), [DOI 10.1016/j.ffa.2010.03.001](https://doi.org/10.1016/j.ffa.2010.03.001). Inversion of a permutation and Frobenius composition preserve ordinary differential uniformity, although inversion is not itself quotiented in the target count.

## Finite upper bound

The modulus 2^28-1=268,435,455 factors as 3·5·29·43·113·127 and has 132,765,696 units. The two maximal proper subfields are GF(2^14) and GF(2^4). On either subfield the exponent reduces modulo its multiplicative group order; a six-input collision inside the subfield therefore rules out the original full-field exponent. The final field is K[u]/(u²+u+512), with K=GF(2^14) represented modulo the binary polynomial of integer encoding 16427. A+B·u is encoded as A|(B<<14). GF(2^4) is explicitly embedded by evaluating its base generator at 22228 in this tower.

| Evidence | Raw unit exponents |
|---|---:|
| Excluded by GF(2^14) restriction | 130,482,688 |
| Additionally excluded by GF(2^4) restriction | 1,141,504 |
| Excluded by the complete residual campaign | 1,141,420 |
| Three standard Frobenius orbits left | 84 |
| Total | 132,765,696 |

The restriction results contain an individual six-point witness for each of 10,402 rejected unit residues in GF(2^14) and four in GF(2^4). Every one of these 10,406 witnesses was transported to and independently rechecked inside the same GF(2^28) model. The 1,141,504 remaining units form 40,768 Frobenius orbits, or 20,386 classes after grouping also by inversion. Four of these Frobenius orbits are inversion-fixed. Two standard inversion classes account for the three positive Frobenius orbits. Exactly 20,384 nonstandard classes remain.

The search used one small logarithm table for each of the coprime multiplicative subgroups of orders 16,383 and 16,385. Norm decomposition and CRT recover multiplicative coordinates without allocating a log table for all 2^28 elements. The recorded primitive generator of the norm-one subgroup is 183,729,277, and the generator of the full multiplicative group is 99,383,505.

The eight fixed shards searched 1,449,205,434 sampled input pairs in total. For every one of the 20,384 classes an actual six-input, equal-output derivative collision was found. A second implementation, using polynomial long multiplication for K and direct tower multiplication followed by ordinary full exponentiation, checked the six inputs of every recorded witness. The aggregate also checked that the sorted candidate list was covered once, with zero unprocessed or unresolved indices. The discovery sample is not used as a positive test: the explicitly verified witnesses are what make the negative conclusion exact.

## Replay

Run from the n28 experiment directory in the w23 research branch. Artifact pins, exact shard commands, per-shard time limits, and source hashes are recorded in `full28-complete-coverage.json`.

```bash
mkdir -p reproduced-inventory
node full28-restriction-inventory.cjs reproduced-inventory
cmp reproduced-inventory/full28-restriction-results.json full28-restriction-results.json
cmp reproduced-inventory/full28-residual-candidates.txt full28-residual-candidates.txt
node full28-subfield-bridge.cjs full28-restriction-results.json > reproduced-bridge.json
cmp reproduced-bridge.json full28-subfield-bridge.json
python3 full28-positive-association.py full28-restriction-results.json > reproduced-association.json
cmp reproduced-association.json full28-positive-association.json
python3 full28-verify.py full28-residual-candidates.txt full28-shard-{0,1,2,3,4,5,6,7}.tsv
```

The final Python command must report 20,384 verified rejections, 122,304 full power evaluations, zero unresolved, zero unprocessed, and zero inventory entries not represented. There is no need to repeat the randomized-looking search: its input generator is deterministic, and the immutable output supplies directly checkable witnesses. To reproduce discovery, compile `full28-probe.cpp` using the exact options in the pilot receipt and run the eight commands from their shard receipts. Each task was capped at 524,288 sampled pairs per candidate, 240 seconds soft and 300 seconds hard. The observed peak per-shard RSS was 33,664 KiB. Execution times may differ on other machines.

The canonical target is `lefttosolve2/open-math-agents`, `statements/oeis-a401119.lean`, blob `31bd532a378d07d1900cf213d0fac125832db78f` at commit `1628738516e1604b29f22905af0a2a9a092fb75c`.
