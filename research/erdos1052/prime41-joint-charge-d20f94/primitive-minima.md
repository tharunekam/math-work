# Sharp signed primitive-sector bounds

A primitive sector can carry a factor of five in its numerator or denominator. The two existing inventory hypotheses imply the following exact minima in the signed sector model. Here `D` is the total available valuation of 41, `41^D < 2^b`, `b+2 ≤ a`, and `a ≡ 2 (mod 4)`.

| Inventory | Required row counts | Previous D bound | Exact minimum D | Least b at this D | Exact minimum a |
| --- | --- | ---: | ---: | ---: | ---: |
| Square times a different prime | At least 3 rows, at least 2 noninverse | 2,304,900 | 2,305,577 | 12,352,249 | 12,352,254 |
| Three distinct primes | At least 7 rows, at least 4 noninverse | 5,238,242 | 5,240,076 | 28,073,980 | 28,073,982 |

Near each prior cutoff, the old aggregate inequality determines the signed inventory. The first case must have two numerator-five rows and one denominator-five row. The second must have four numerator-five and three denominator-five rows. The total lattice charge must be zero in both cases. Its residue gives `D₀ ≡ 262 (mod 3317)` and `D₀ ≡ 2533 (mod 3317)` respectively for the sum of row valuations `D₀`. Taking the first residue at or above the old bound and then using `D₀ ≤ D` gives the sharp lower bounds in the table. The preceding a bounds under these same hypotheses were 12,348,626 and 28,064,158.

## Attaining rows

Every listed row has numerator binary exponent zero. A plus sign puts five in the numerator, and a minus sign puts five in the denominator. Its ordinary Euler factor is `(p+1)/p`. The Lean certificate proves that every displayed `p` is prime and exceeds 8191, and that the valuations and the ordinary primes within each list are pairwise distinct.

| Inventory | Five | 41-exponent | Denominator power of two | Ordinary prime p |
| --- | :---: | ---: | ---: | ---: |
| Three rows | + | 1,095,395 | 5,868,638 | 53,987 |
| Three rows | + | 1,098,712 | 5,886,409 | 55,399 |
| Three rows | − | 111,470 | 597,204 | 54,059 |
| Seven rows | + | 1,151,784 | 6,170,745 | 95,339 |
| Seven rows | + | 1,168,369 | 6,259,600 | 123,083 |
| Seven rows | + | 1,175,003 | 6,295,142 | 139,291 |
| Seven rows | + | 1,181,637 | 6,330,684 | 160,409 |
| Seven rows | − | 181,127 | 970,395 | 116,663 |
| Seven rows | − | 187,761 | 1,005,937 | 131,129 |
| Seven rows | − | 194,395 | 1,041,479 | 149,689 |

`Prime41PrimitiveChargeCongruence` gives universal implications under the signatures of the earlier `PrimitiveJointBudget` theorems. `Prime41PrimitiveChargeAttained` checks the exact rational row bounds, ambient forced-prime product, inventory counts, and strict binary brackets. Together they prove sharpness under these conditional hypotheses. The full unitary-perfect-number problem requires its own support and multiplicative constraints.

## Replay

In this directory, with the official Lean 4.33.1 release on PATH, run the command below. Each fresh object is checked independently.

```sh
python3 replay.py . /tmp/new-primitive-check \\
  CertifiedLogRotation RotationPowerLadder RotationPowerCells RotationSectorCut \\
  RotationSectorBounds JointSectorBudget PrimitiveJointBudget \\
  Prime41PrimitiveChargeCongruence Prime41PrimitiveChargeAttained
```

The output directory must begin empty. The compiler and checker receipts are in `receipts/`. The original signed-budget dependency is Git blob `9a733503185d13e1ae1be9bd091d85a6d34abc18`. Session `sess-20261208-2247-d20f94`.

## Charge identity and clean replay

For signed primitive rows, write \(U,P,I\) for the numbers of plain, positive-five and inverse-five rows and \(V,R,B\) for the sums of the corresponding sector fields. The integer charge inequality gives a nonnegative excess \(Z=17771V+7701P+3317B-3317R-7702I-U\). The identity \(2794\cdot17771-14969\cdot3317=1\) yields \(V\equiv2794Z+2794U+785P+2009I\pmod{3317}\). Thus on the equality case \(Z=0\), the profiles \((U,P,I)=(0,2,1)\) and \((0,4,3)\) force residues \(262\) and \(2533\), respectively. In the two near-threshold ranges, the aggregate Euler inequality, joint exponent bound and original count hypotheses establish equality before the congruence is applied.

The [paired replay](receipts/primitive-paired-replay.json) lists compiler and kernel results for the two new proofs. The [complete replay](receipts/primitive-clean-replay.json) records the same checks on all nine modules from a fresh directory.
