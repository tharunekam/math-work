# Single-file arithmetic certificate

[Verified input](SunDigitArithmeticDataA62e.lean) · [Native receipt](receipt.json) · [Raw compiler, replay and audit streams](accepted.zip) · [Archive checks](provenance.json)

Use this layout when a consumer already imports SunDigitArithmeticDataA62e as a single module. Stage this file under that name in place of the previous monolithic candidate. Use either this layout or [the nine accepted files](../arithmetic-accepted/README.md) for the same declarations. Recheck any downstream import arrangement, including a declaration-free forwarding module, in its own environment.

The exact Git blob is 4d2f99fac712c95876a703cf44c3f33aaebe4570. Its SHA256 is 6ad27fdd2acc2ff0f083f898f6bd6f8551704d17a6dd73401419650ddfb36137. Removing one comment and two scoped local irreducibility commands recovers the original 09101aa13e5d37848fab19cbea9d0891da3985f8 byte for byte. All conditions and theorem statements are unchanged.

[Run 48461709646](https://github.com/tharunekam/math-work/actions/runs/48461709646) at b5b63576c59fd10c92a3dc37ebab90fa699d3286 compiled both files, freshly replayed them in stock Lean 4.33.1 and checked 15 inherited and 7 owned theorem names. It checked the source census of 59 private proofs. All seven owned type and axiom reports match the accepted split version exactly. The source, compiled object and command-stream hashes were independently checked against the downloaded artifact. The older [pre-repair split](https://github.com/tharunekam/math-work/actions/runs/48459972363) timed out in terminal compilation after 49 theorem reports. That terminal source predates the scoped repair.

The exact arithmetic result establishes eligibility for the 231-step schedule. It has no extra hypotheses. Its application to counts of safe integers and the registered Sun question involves separate theorems.
