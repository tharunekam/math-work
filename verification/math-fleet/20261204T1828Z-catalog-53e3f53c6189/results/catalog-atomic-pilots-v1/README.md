# Atomic RUP pilots: independently accepted bounded checks

Run: https://github.com/tharunekam/math-work/actions/runs/47417252507
Source: 601e613ad52ca0aa813c31f6e70b5584da03c0aa

The longest individual step and the heaviest 32-step block, split into separate single-step declarations and symbolically composed, both passed. The request checks 33 distinct additions and all 46 required declarations: 12 inherited and 34 fresh. Every fresh report uses only propext. No reports are missing or duplicated.

The longest step completed in 3.807785 seconds at 2,074,996 KiB peak RSS. The 32 separate declarations and their symbolic composition completed in 19.639791 seconds at 1,893,396 KiB. The independent audit completed in 0.803167 seconds at 1,569,972 KiB. Cgroup memory counters remained zero. The same 6 GiB container limit and 4,500,000 KiB process RSS guard were retained.

The exact 31,591-byte receipt has SHA256 4584516a5364332cbbfa35b996324c1f0b36fbf228f56f0decb73caad9314243. The actual 69,684,083-byte ZIP has SHA256 886fd67b263d38194899b9491f506ed10cc96b231f6b53e60e69c8f35cab3505. The independent mixed-reuse reader passed all 12 receipt gates and all 17 artifact acceptance gates. It verified frozen packet bytes, source/runtime/object identities, the exact accepted prior evidence, and both current and prior raw axiom logs. Its actual result is mixed-receipt-readback.json.

Eight modules are reused_verified from accepted probe run 47405204675 and are explicitly not fresh compilations. Both pilot modules and the independent 46-report audit compiled freshly. The reader was first exercised on the real failed 32-step artifact and correctly kept that request failed.

The complete 19,836-addition scan remains a separate obligation. This evidence supports a measured per-step construction; it does not itself accept the full refutation. Actions artifact 15884682256 expires 2027-03-04. The exact records and every artifact-member hash are retained here; large reproducible compiled objects are not duplicated in Git.

bounded_pilots_independently_verified: true
concrete_catalog_refutation_independently_verified: false
official_checked: false
full_root_accepted: false
publication_ready: false
