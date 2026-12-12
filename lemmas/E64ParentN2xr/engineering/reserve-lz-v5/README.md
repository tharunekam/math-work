# Optional V5 certificate-size reserve

**Status: OPTIONAL_RESERVE_NOT_APPLIED.** Use only if a concrete checker repair exceeds the 182-byte size margin of the fixed V5 candidate. The candidate, its builder and its packed-data manifest have not been changed.

The bounded search tries match thresholds 40, 48, 56, 64, 76, 88 and 104 bits, retaining the current encoding on ties. It changes 49 certificate encodings and saves **633 bytes**, without changing the decoder or any decoded natural number.

Applied by itself to exact V5, the reserved representation would produce:

- 523,473 bytes, leaving 815 bytes under the unchanged 524,288-byte cap.
- SHA-256 `b0602c9b756b10bf1bbea4bf43ba6f684627582c698954354f7a1405bbb419fb`.

No such candidate file was written. The predicted size and digest were computed in memory.

## Files

- `threshold-reserve.json`: hash-bound replacement plan. Each entry names an index in the unchanged parent `packed-flat-manifest.json`, verifies its original-value hash, and supplies the improved expression.
- `ReserveEqualities.lean`: all 49 changed representations proved equal to their original integers using `decide +kernel`.
- `reserve-equalities-receipt.json`: exact strict Lean 4.33.1 command, input hash, empty stdout/stderr and exit code 0.
- `prepare-reserve.mjs`: deterministic bounded preparation script; writes only the reserve plan and equality source in this directory.

The strict equality run completed in 4.00 seconds. It requested no .olean output. These are representation equalities, not acceptance of an assembled parent theorem.

The immutable base candidate is SHA-256 `8cc124a28e2ef4de67c9d5429cc495a1ce8103540b3d7a077b4e908a02580241`; the base packed manifest is `21a035d97634912fd509de10c5b59540ea6c5461a830d7014666397983b5d498`. Applying the reserve after unrelated source repairs requires a deliberate integration and a fresh complete checker run; the predicted candidate digest above describes only this reserve applied to the fixed V5 snapshot.
