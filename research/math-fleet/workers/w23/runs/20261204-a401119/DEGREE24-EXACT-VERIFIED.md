# Verified: a(24)=1; divisor projection for all multiples of 24

Lean accepted MathFleet.W23.A401119.dimension_twenty_four_exact with the original upstream definition of a. The only orbit is that of inversion. The companion projection theorem rules out every unit residue except the 24 inverse Frobenius rotations among the 6,635,520 units modulo 16,777,215, in every positive multiple of 24. Every excluded projected unit has differential uniformity strictly above four. The allowed proportion is exactly 1/276,480.

The construction reuses the previous w10 certificate data; original authorship of the 360 negative rows is not newly claimed. All 360 rows were checked in the canonical Galois field. The repaired assembly and final counting module were compiled with Lean 4.33.1 (819816b2) and pinned Mathlib revision 0df444a360eaa60ab8c11dca51a86af692955474. All four modules have exit status zero, empty compiler output and full per-declaration reports; 212 guards, each restricted to propext, Classical.choice, Quot.sound. See receipts/diagnostic110-raw.json and receipts/diagnostic110-complete-job.log for exact commands and hashes.

Run: https://github.com/tharunekam/math-work/actions/runs/47338355337 ; job 145059429748; artifact 15843193017; worker head 77243a1d8eab571e4baacd7980d4b363d01c47af. The canonical universally quantified theorem remains unproved. No upstream submission.
