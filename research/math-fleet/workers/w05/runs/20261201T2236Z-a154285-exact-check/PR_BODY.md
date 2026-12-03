## Purpose and scope

This PR proves the exact finite obligation `oeis-a154285.R1.H1`: every integer `n` from 5 through 300 can be written as an odd prime plus two Lucas numbers, with at least one Lucas summand odd. The separate `n > 300` obligation is outside this proof's scope.

## Proof

The first six Lucas numbers, indexed from zero, are `2, 1, 3, 4, 7, 11`. The proof uses `decide +kernel` to verify all 296 inputs by searching ordered pairs among these six indices. Each witness must satisfy primality, the two parity requirements, and the exact sum equality; the equality also rules out spurious witnesses from truncated natural subtraction.

The final theorem translates an arbitrary `5 ≤ n ≤ 300` into `j = n - 5 : Fin 296` and returns the same witnesses in the original registered statement. Independent review checked every finite case and the exact source-to-target transport.

## Provenance and identity

This is the recovered 919-byte w05 finite proof. The imported finite-range reduction credits `@dogaozden`, and the original registered statement credits `@azmiozgen`. Both prerequisite files are byte-identical at current main and pinned checker commit `e191f84ed55c2358d609a1160837cbc1397e06bd`.

Proof SHA256: `7ff9cd41ca2c085a8f3a80b34563afe74892655de20513b885cdbf03497b1815`.

```lean
example : _root_.OMA.R_oeis_a154285_R1.H1 := _root_.OMA.solution
```
