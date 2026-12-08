# Controlled Rule 30 on a finite strip

At each tick the same two western boundary bits drive every initial state. The proofs use the triangular update \(x'_j=x_j\\mathbin\\oplus(x_{j-2}\\lor x_{j-1})\). The all-width paper argument is in [ALL-WIDTH-CONTROL.md](ALL-WIDTH-CONTROL.md).

The clean native replay of source commit `5a0eecf568b78437b80102c169b6df9c8d4c5f9b` checked 32 modules and 95 printed axiom declarations with the released Lean 4.33.1 compiler. Each source is bound by SHA-256 to its original compiler receipt. The separate affine-character theorem has also passed its native check.

* `DrivenPascal.lean` proves the full mixed-derivative identity for every input row, elapsed time, support order and common western control sequence. `DyadicGate.lean` proves the resulting zero equations at every multiple of the required power of two.
* `DrivenMapNormal.lean` proves that whenever \(w\\le 2\\cdot2^r\), every physical width-\(w\) block of length \(2^r m\) is a product of legal monomial shears. The conclusion compares the maps on every initial strip state.
* `DrivenWordCoordinates.lean` identifies the alternating coefficients on those physical programs with the corresponding word characters. `ControlsDetectCharacters.lean` shows that a character vanishing on every fixed-length physical block vanishes on the entire legal word group, when \(w\\le 2\\cdot 2^r m\) as well. `AffineControlDetection.lean` proves that a character constant on every such block has constant value zero.
* `LegalMaskCount.lean` and `LegalMaskDistinct.lean` give the closed free-coefficient counts and establish that every legal monomial occurs exactly once in the enumeration. `ExactWidthTwo.lean` proves the optimal one- and two-cell elapsed times of one and two ticks respectively. Its four declarations are axiom-free.

Run `python replay_control.py` with the released Lean 4.33.1 on PATH. [Clean compiler output](native-control-4.33.1/clean-5a0eecf5.txt). [Source-bound finite-group generation run](https://github.com/tharunekam/math-work/actions/runs/48002942263).

The separate Mathlib run checks the step from character detection to equality of generated subgroups. The singleton center-frequency problem and its pending canonical reduction have independent statements and verification gates.
