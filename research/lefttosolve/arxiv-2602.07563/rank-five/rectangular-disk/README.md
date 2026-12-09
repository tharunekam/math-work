# Rank-five rectangular matching integrals

For all natural dimensions $m,n\ge5$, the exponential-board matching integral for five assignments has no zero in $|z|<mn/5$. Its cleared numerator has no zero in the larger closed disk $|z|\le26mn/125$ for all real $m,n\ge5$. The denominator and the original positive-density integral each appear explicitly in Lean. [Proof](proof.md) · [physical integral](../../lean/RankFivePhysical.lean) · [spectral bound](../../lean/RankFiveDirectDiskJoined.lean)

## Replay the exact data

From this directory, run the following with Python 3. The default replay uses only the standard library and checks the archived Lean files in place.

```bash
python3 -B reproduce.py --receipts
```

The replay verifies all 41 source hashes and their import order. It reconstructs the signed integer tensor from 1,331 exact rational evaluations of the original recurrence. It then regenerates seven arithmetic modules byte for byte, checks all 605 disk inequalities and their recorded minimum margins, and checks the 46 scalar expressions against the twenty predecessor equations. It verifies all 6,237 intermediate Horner entries and all 5,376 integer evaluations used in the polynomial identity. The five rectangles and their integer multipliers are the only numerical certificate input. [Certificate](rank5-boxes.json) · [minimum margins](box-margins.json) · [module hashes](source-closure.json)

## Replay Lean and the axiom audits

Use the Lean 4.33.1 toolchain and the Google DeepMind formal-conjectures checkout at commit 9097e2f90e66d2f6244209cb1c07f7120d17ec53. The Mathlib commit is 0df444a360eaa60ab8c11dca51a86af692955474. With the pinned cache installed in that checkout, pass the absolute path to this script from its Lake environment.

```bash
lake env python3 -B /absolute/path/to/rectangular-disk/reproduce.py --receipts --lean
```

The command creates a temporary build directory, compiles the 41 sources in dependency order and runs the 119 named axiom audits. The script checks the toolchain, Lake manifest and project commit. It accepts only propext, Classical.choice and Quot.sound. The root-level receipts contain a compile exit, source hash and individual audit results for each declaration, along with the GitHub Actions run and immutable source commit. [Recurrence checker receipt](../../rank-five-full-equation-lean-receipt.json) · [physical checker receipt](../../rank-five-physical-rectangle-lean-receipt.json)
