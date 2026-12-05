# Complete positive inputs for 506 additional pencil curves

The coefficient-pencil search produced 854 distinct primitive curves with at least three observed positive inputs. After reconciliation with the original 95 curves and the union of the earlier 381-curve and 531-curve censuses, 506 of the remaining curves had exactly three observed inputs.

Every positive integer input of each of those 506 curves is now determined. The result has 505 curves with exactly three positive inputs and one with exactly four. The coefficient and complete input lists are in `pencil-additional-fibers.json`.

## The additional fourth input

For coefficients ((1,56,220865)), the complete positive input set and corresponding positive square roots are

| Input | Square root of the product |
| --- | --- |
| 3 | 21164 |
| 33 | 676906 |
| 3943 | 870870696 |
| 1072477 | 3906066656778 |

The fourth input is outside the original pencil scan's input interval from 1 through 8192.

## Complete enumeration

The verifier calls the shared `genericCover` entry for each curve. It enumerates the squarefree triples permitted by pairwise coefficient differences, applies the exact local square tests, and then resolves every surviving triple by effective generalized Pell methods.

Paired classes use the certified two-field logarithmic bound and interval reduction from `complete-three-fibers.mjs`. Classes with longer second periods use the first-field exponent bound and synchronized modular sieve from `single-orbit-exponent-sieve.mjs`. The proofs and completeness conditions are in `CompleteThreeFibers.md`, `SingleOrbitExponentBound.md`, and `LargeOffConicFibers.md`.

The public verifier replay completed all 506 curves. It resolved 4394 surviving squarefree classes through 4075 paired classes and 319 single-field classes. The paired checks examined 201376 orbit pairs. The single-field checks resolved 1241 generalized Pell orbits using 3320538 modular tests. The largest single-field modulus stage was 349.

All returned input-product square roots were checked with exact integer arithmetic. The finite candidate-selection interval imposes no bound on the positive inputs covered by this classification.

## Reproduction

Run the full additional-fiber verifier from the repository root.

```sh
node research/math-fleet/workers/w122/mo-511399/projective-grids/verify-pencil-additional-fibers.mjs
```

The output includes the complete input sets and the method and counts for every squarefree class. The expected aggregate counts are in `pencil-additional-receipt.json`.

The earlier pencil selector now accepts `--all` to include its 854 initial model records in its JSON output. Its existing default output and checks are preserved.

The eleven original five-input models and the original problem's unrestricted existence question remain covered by their separate research records.
