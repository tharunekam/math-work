# Resolution certificates for the 101 cases without decisions

The frozen 990-case decision table has 101 entries with empty decision lists. Each of these cases has a single resolution chain over the original 9,538 selected rows and 14 sign units. The independent checker rebuilt the 26,849-row matrix, applied the original selection mask, and compared the packed rows and all signed literals in their original order. It verified all 101 case numbers, words and parent lists. Each resolution read had one complementary pivot and every final clause was empty. There were 3,284 parent references, 3,183 resolution steps, and at most 141 parent references in one chain.

Run the following from a clone of the working repository with Node.js and Git available.

```sh
node verification/e107-reduced-9538/packed-unit-cases/replay.mjs
```

An optional first argument supplies the frozen V6 file when its Git object is outside the clone. The script checks the Git identities of the matrix generator, the full V6 proof and the packed Lean source. [Independent replay and case numbers](independent-replay.json).

[PackedUnitCases.lean](PackedUnitCases.lean) is an isolated Lean experiment. It stores up to 64 rows per block and uses a balanced tree for block lookup. It proposes a kernel-computed statement for all 101 entries and a proof ruling out a valuation satisfying their selected rows and sign bits. The local host went offline before this new file could be compiled. [CoreTraceAndFleet.lean](CoreTraceAndFleet.lean) is byte-identical to the dependency in the [previously kernel-checked eight-module projection](../conditional-proof). Its SHA-256 is `35f3e322237dcb76d4ce07199d38645674a971f3fa68b2d98474f75741231e54`.

To test the two files from this directory, put stock Lean 4.33.1 (commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`) on PATH, then run:

```sh
export LEAN_PATH="$PWD"
lean -j1 -DElab.async=false -DwarningAsError=true -o CoreTraceAndFleet.olean CoreTraceAndFleet.lean
leanchecker CoreTraceAndFleet
lean -j1 -DElab.async=false -DwarningAsError=true -o PackedUnitCases.olean PackedUnitCases.lean
leanchecker PackedUnitCases
```

The [full frozen replay](../numeric-replay/frozen-cases-replay.json) also executed all 990 prescribed traces independently, including the final 40 beyond the last observed local compiled Lean output. The [official full-file run](https://github.com/tharunekam/math-work/actions/runs/48202985315) is tied to the original V6 bytes.
