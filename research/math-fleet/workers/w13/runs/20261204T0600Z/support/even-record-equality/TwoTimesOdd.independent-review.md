# Independent review of the odd-half equality

**All five declarations and their compiler receipt pass review.**

| Artifact | SHA-256 |
| --- | --- |
| `TwoTimesOdd.lean` | `6fb99ff1038c74e0f67a4e9f5cedcb8bc7c637da1f4979213365107b0033768a` |
| `TwoTimesOdd.receipt.json` | `f53adf6c5664db49f2e629f8e432ed29df7ffdad63eb8e1934aa0f457a49ff4f` |
| `TwoTimesOdd.stdout.log` | `2739720a60c3d79eccfd8aff516a82c5d1bafa6f2745e547e0935f4071d9af40` |
| `TwoTimesOdd.stderr.log` | `398821b37942ace11e06404c471c2caccf967f01ce609a08972eb2556b20ab64` |

For odd a, coprimality gives `tau(2a)=2 tau(a)`. Consequently the score
equality at `r=2a` gives `2(a+tau(a))=n+2`. Writing `n=360360t` yields
`a+tau(a)=180180t+1`. Its residues are 1 modulo four and `4t+1` modulo
eight. In particular `tau(a)` is even. Odd a is positive, and a positive
square has an odd divisor count because each prime exponent is even.
The resulting nonsquare conclusion for a is valid, including the boundary
case a=1, which cannot satisfy the wheel and score hypotheses together.

| a modulo 4 | r=2a modulo 8 | tau(a) modulo 4 | tau(r) modulo 8 |
| ---: | ---: | ---: | ---: |
| 1 | 2 | 0 | 0 |
| 3 | 6 | 2 | 4 |

These two cases exhaust odd a. The conclusions require the stated score
equality and establish necessary arithmetic conditions for an attaining
index. They supply no independent assertion that this index is a strict
record or that an endpoint satisfying every divisor budget exists.

I recomputed all four file digests and matched the receipt's stored output
to both raw logs. It records a strict Lean 4.33.1 check with the pinned
Formal Conjectures and Mathlib revisions, unchanged source, exit zero in
2.70 seconds, and five axiom reports containing only `propext`,
`Classical.choice`, and `Quot.sound`. The compiler emitted no warnings.
