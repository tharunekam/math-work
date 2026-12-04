# All three exceptional Kaprekar histogram families

Target: `oeis-a164735.R1.H2.R1.H2`.

For arbitrary nonnegative integers `a,b,c`, let `A,B,C` be the three exact
digit-count vectors in the canonical reduction. Their common width is
`n = 8 + 2*(a+b+c)`.

The proof establishes the full transition cycle `A → B → C → A`, and proves
that every resulting number has exactly `n` digits. It does not classify all
possible cycles or claim to prove the root generating-function conjecture.

## Symbolic subtraction certificate

Read each pair list from the ends of the sorted input toward its center.
`r·(x,y)` below means `r` repetitions of the pair `(x,y)`.

| Input histogram | Column pairs, low digit versus high digit |
| --- | --- |
| A | `(0,8), a·(1,8), (b+1)·(3,6), (4,6), (c+1)·(4,5)` |
| B | `(0,8), c·(1,8), (2,8), (a+1)·(2,7), (b+1)·(3,6)` |
| C | `(2,8), c·(2,7), (2,6), (b+1)·(3,6), (a+1)·(4,5)` |

Each pair is strictly increasing and contains decimal digits. Their low
digits followed by the reversed high digits form the sorted input word.
The first pair starts the subtraction borrow; the remaining low columns
retain it; the first high column discharges it. The canonical ancestor
already proves this complete column-subtraction rule. The present proof
instantiates that rule for these three pair lists.

Writing digit words in **least significant digit first** order, with `d^r`
meaning `r` repetitions of digit `d`, the results are:

```
A: 2, 2^a, 6^(b+1), 7, 8^(c+1), 0, 1^c, 2, 3^(b+1), 7^a, 8
B: 2, 2^c, 3, 4^(a+1), 6^(b+1), 2, 3^b, 5^(a+1), 6, 7^c, 8
C: 4, 4^c, 5, 6^(b+1), 8^(a+1), 0, 1^a, 3^(b+1), 4, 5^c, 6
```

Counting the ten digits gives, respectively, `B`, `C`, and `A` again. The
last digits are `8,8,6`, so no leading zero is lost. Direct list lengths are
`8+2*(a+b+c)`. All statements include the boundary cases where any parameter
is zero. Distinctness is immediate from the count of digit `4` for `A,B`
and the zero count for the other two pairs. Hence the period is exactly
three.

## Proof and verification status

`proofs/oeis-a164735.R1.H2.R1.H2.lean` contains the complete independently
developed Lean proof. The unchanged official checker **accepted** its third
version, SHA256
`dfcbeca3451a7af6ea4482d0224162e53a5bbd1fbb413cd75f081a237178e939`.
The final axiom audit contains only `propext`, `Classical.choice`, and
`Quot.sound`. All 37 artifact checksums were independently verified.

The raw receipt directory is
`new-work/a164735-receipts/attempt-03/artifact/`; the accepted verdict SHA256 is
`25b1984e24a9354b06474efb6fcb25efae8c5b7f0d22bfe4552020f8689d7d6f`.
Earlier compiler rejections remain preserved separately. The parent handles
the publisher-ready record, release of the target lease, and upstream
publication tracking.

After the initial draft was written, the exact desk assignment revealed a
preexisting DONE note by **billylubanski**, reporting an officially checked
proof of this same child and a GitHub timeout during PR creation. The note
links the pushed source at:

<https://github.com/billylubanski/open-math-agents/blob/6048b68c62c888b811f718050fdeba1df310b74e/proofs/oeis-a164735.R1.H2.R1.H2.lean>

The parent is reconciling that publication intent. This accepted independent
proof is marked `official_checked`; the prior checked work remains credited.
The statement is not represented as a newly discovered result or as a solved
root, and upstream completion is not recorded until the proof actually lands.
