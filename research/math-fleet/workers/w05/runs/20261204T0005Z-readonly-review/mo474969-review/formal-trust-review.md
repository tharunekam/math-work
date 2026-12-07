# W03 formal statement and trust review for MO 474969

The archived Lean run records a proof of the exact **proposed** factorial inequality. I matched the later archived proof and statement to the inputs of that run and checked the source and its recorded axiom report. The distinction that matters for reuse is that W03 proved the proposition separately from the admitted placeholder used to declare its type. The original receipt records no catalog admission, official OMA verdict, upstream PR, or merge.

## Proposition and boundary cases

The root declaration `OMA.S_mo_474969.main` quantifies over natural numbers $p,a_0,a_1$ with $2\le p$, $a_0\le p-1$, and $p\le a_1$. In particular, composite $p$ and $a_0=0$ are included. Define, for this description only,

$$
F(b)=\frac{(a_0+bp)!}{a_0!\,b!},\qquad
w_b=\binom{a_1}{b}\frac{1}{p^b}\left(1-\frac1p\right)^{a_1-b}.
$$

The conclusion is $\prod_{b=1}^{a_1}F(b)^{w_b}\le F(a_1)^{1/p}$. The product includes both endpoints and omits $b=0$. Factorials and binomial coefficients are taken in the naturals and cast to the reals before division or weighting. Natural subtraction in $a_1-b$ agrees with integer subtraction on this interval. The outer powers use real exponents. The proof's use of $(1/p)^b$ and $pb$ at the helper interface is accounted for in the concluding simplification by `div_pow`, `one_pow`, and `Nat.mul_comm` (proof lines 183–191).

## How the placeholder is isolated

The statement module contains a single theorem, with a `sorry` at line 24. The historical statement build reports this warning. The proof imports that module, defines its own helpers in `MO474969`, closes that namespace, and then declares `OMA.solution : type_of% @OMA.S_mo_474969.main`. The only use of the proposed theorem in the proof source is to obtain this type. The body constructs its proof from positivity of the factorial ratio, an upper bound on its logarithm, and the first moment of the binomial weights. No premise invokes the placeholder.

I inspected the full proof, its imports, its declarations, and the closing proof body. The proof has no `sorry`, `admit`, extra axiom declaration, `native_decide`, unsafe implementation hook, custom elaborator or macro, or local option or notation that changes the meaning of the guard. The only non-Mathlib import is the matched proposed statement module. The archived guard appended a root-qualified type assignment to the exact proof bytes, followed by `#print axioms _root_.OMA.solution` and `#check _root_.OMA.solution`. Its axiom output lists precisely `propext`, `Classical.choice`, and `Quot.sound`. This checks transitive dependencies and is the evidence that the submitted proof did not inherit the placeholder's `sorryAx`.

## Evidence binding

| Input | Bytes | SHA-256 |
| --- | ---: | --- |
| Proposed statement | 979 | `1baf643fad4c12a6c016aa0b14e56e11940be43a61c59263a03467b180b827ac` |
| Submitted proof | 8,265 | `ba9fa537ce5e3b22962dbe714b6d5c6bfe72512a4bfdea3a09b3deba9f0465e8` |
| Submitted proof plus original guard suffix | 8,399 | `8f0d31800fc310f89ede69b1b8ead8c805e55a135e2f8a1f298e776747fd81cd` |
| Original kernel receipt | 6,366 | `f5dcde1b62180bc26a9865b45fe9e6cd3858c605b641f29268f530124c8b5248` |

The source hashes at commit `f8c48f00f8a2bf987d57770f508fb36366f513ee` match receipt fields and staged Git blobs at `b446e9c5453a1cf3bdc9cd5bf3bf6fbc59b5cfb6`. I rebuilt the guard from its original prefix and suffix and matched both the SHA-256 and staged Git blob ID. For each of the version, statement, proof, and guard commands, the receipt gives exit code zero, empty stderr, and stdout whose SHA-256 and Git blob ID match the archived log. The original run identifies Lean 4.33.1 and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. This review checked archived source and outputs. It did not run Lean again, attest the original executable, check the current upstream catalog, or review the external question's provenance.

[Proposed statement](https://github.com/tharunekam/math-work/blob/f8c48f00f8a2bf987d57770f508fb36366f513ee/research/math-fleet/workers/w03/runs/20261203T2157Z-foreground/proof/statements/mo-474969.lean) · [Proof source](https://github.com/tharunekam/math-work/blob/f8c48f00f8a2bf987d57770f508fb36366f513ee/research/math-fleet/workers/w03/runs/20261203T2157Z-foreground/proof/proofs/mo-474969.lean) · [Original kernel receipt](https://github.com/tharunekam/math-work/blob/b446e9c5453a1cf3bdc9cd5bf3bf6fbc59b5cfb6/research/math-fleet/workers/w03/runs/20261203T1141Z-mo474969/integration/KERNEL_RECEIPT.json)
