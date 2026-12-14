# Exact original row 643 certificate

Session: `sess-20261214-0603-7a76`.
Claim: `519eaa088665e27a823dc4f9ac9895ecec625d18`.
Published candidate: `084e604b6df703548e387a6c533425f8db8548c4`.

All 25 candidate modules passed strict compilation on Lean 4.33.1, commit
`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, using `--trust=0 -j1
-DElab.async=false -DwarningAsError=true -M3500`. Every compilation emitted
empty stdout/stderr and exited 0. The fixed 300-second command limit was
preserved. No failed attempt, retry, source repair, or budget increase was
needed. Segment 19 took 239.908 seconds; Final took 18.417 seconds.

The independent clean snapshot compilation, literal contract, named axiom
audit, and all-module native replay remain a separate canonical gate. Do
not infer that they have completed from these development receipts.

## Original statement and source

Original immutable source:
`tharunekam/math-work@61fa3e91347285df3e135ed9ecc204f34b9a0f56`, path
`lemmas/E1052H3Ced9/remaining/CellSixHoles3253.lean`.

Git blob: `5ed03a619d2196b0b11a187b59401fea982e50fd`.
SHA256: `0dc733f13d47d868b52e8c9a03e52dde9028f858c8309a35abd2d914f2755115`.
The original file is preserved unchanged under `original/`.

Final module: `lemmas.E1052Session7a76.Row643.Final`.
Namespace: `E1052Session7a76.Row643`.
Public theorems `position`, `accepted`, and `closed` retain the original
table index 6, full packed certificate, exact `.sixHoles` Boolean acceptance
for base 3253, and `(searchMode 3253 53 .sixHoles).unresolved = 0`.
Final SHA256:
`54d5b3d447f689d00f0ac05e8c3189575a6436ff7c538ec564c75ccd79548198`.

## Proof construction

The certificate has exactly 620 actions: 45 lower, 223 branch, and 352 prune
digits. Its cutoff exponent is 60. The initial search depth remains 55,
with the original state `⟨2048,[31,223,607],Fraction.one⟩`.

The data generator emits 21 full literal cursors. Twenty segments each have
a fuel allowance of 32; the last consumes 12 actions and halts at the empty
frontier, leaving 20 unused fuel. Each transition is checked with
`decide +kernel` against the complete pending frontier and remaining code.
The initial expansion is checked independently and the endpoint is exactly
`([],0)`. Native generation supplies untrusted data only.

The frozen exact residual theorem composes the 20 checked transitions, and
the original `test_of_residual` interface restores the unchanged exact
Boolean acceptance statement. Original Witeg/d425/324f/ced9/f2f3 credits
and all original generic inputs remain unchanged.

## Files and receipts

* `GenerateRow643.lean`: untrusted literal-cursor generator.
* `generate_modules.py`: deterministic emitter of the checked modules.
* `row643-cursors.json`: generated data, not an acceptance receipt.
* `row643-generated-manifest.json`: hashes of all 22 new proof modules.
* `development.py`: exact development command driver.
* `development-receipts.json` and `development-logs/`: all 28 commands,
  exact argument vectors, source hashes, raw streams, times, and exits.
* `review/Row643Contract.lean`: independently transcribed literal target
  contract, owned by the separate reviewer.

Compilation order is the same frozen `PureNumericDefault`, residual
`Composition`, and cached `Adapter`, followed by `Cursors`, `Segment00`
through `Segment19`, and `Final`. The contract follows Final in the
canonical verification build.

The new proof modules occupy 63,958 bytes. The full frozen dependencies
plus these modules total 429,051 bytes before import/comment removal.
This is below the 524,288-byte limit; no flattened-file build is claimed.

The candidate is frozen after its successful development gate. No other
packet row, whole-H3 assembly, registered stock acceptance, or upstream
publication is asserted by this component proof.
