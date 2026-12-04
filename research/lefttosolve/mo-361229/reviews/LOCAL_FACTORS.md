# Independent review of the local factor correspondence

**Verdict.** The two Lean modules establish a bijection of the factor indices induced by the given abstract product-ring isomorphism, together with an actual ring isomorphism on each matched pair of factors. Evaluation commutes with these isomorphisms. The residue-field equivalences, equality of residue-field cardinalities and equality of factor Krull dimensions all refer to this same matching. This verifies the local-factor step of the written proof of MO 361229.

## Why the construction recovers each ring

For a product of commutative local rings, the idempotent having a one in coordinate $i$ and zero elsewhere is nonzero and primitive. If a nonzero primitive idempotent $e$ is given, some coordinate $e_i$ is nonzero. Every idempotent of a local ring is either zero or one, so $e_i=1$. The indicator of $i$ is a nonzero idempotent below $e$ in the multiplication order. Primitivity forces it to equal $e$. Two different indicators are distinguished by evaluation in one of their coordinates. Accordingly, `coordinateEquiv` is a bijection onto exactly the nonzero primitive idempotents.

Both the isomorphism and its inverse preserve this algebraic characterization, giving `indexEquiv R S φ` and the identity `map_coordinate`. If $j$ is the coordinate matched with $i$, the forward factor map sends $a\in R_i$ to the $j$th coordinate of the image of the vector supported at $i$ with value $a$. The inverse uses the symmetric construction with the inverse of the given isomorphism. Multiplication by a coordinate indicator projects onto its coordinate summand. This proves the two inverse identities even for elements of the full product with infinite support. The resulting `factorEquiv` has type `R i ≃+* S (indexEquiv R S φ i)`. The theorem `factorEquiv_eval` identifies its value on $x_i$ with the matched coordinate of $φ(x)$ for every product element $x$.

The factors are commutative rings equipped with mathlib's `IsLocalRing`. In this checkout that class extends `Nontrivial`, as required when distinguishing a coordinate indicator from zero. The argument does not assume the product itself is nontrivial. For an empty index type the product is the one-element ring and there are no nonzero primitive idempotents. The recovered bijection implies that the other index is empty as well. Infinite index types are admitted throughout. The proof uses evaluation and a single-coordinate projection, so never needs an infinite sum of idempotents. The classical choice used in the formal bijection is recorded in the axiom output.

## Invariants and application to MO 361229

`residueFieldEquiv` applies `IsLocalRing.ResidueField.mapEquiv` to the recovered factor isomorphism. In pinned mathlib this map descends the isomorphism and its inverse to the residue fields. The formal conclusion gives an actual field ring isomorphism even for infinite fields. `residueField_card_eq` transfers `Nat.card` along its underlying equivalence. For finite residue fields this gives the required ordinary cardinality; the theorem does not establish finiteness. `factor_krullDim_eq` applies ring-isomorphism invariance of Krull dimension to the same recovered factor equivalence.

The hypothesis about the products is explicit. Applying the result to the registered profinite completions still requires the identification of each compatible-family inverse limit with the product of its completed localizations at maximal ideals. Further arguments must identify the relevant geometric dimensions, count irreducible components, and establish analytic reducedness. The two modules do not prove the original profinite-domain implication.

## Verification evidence

I recomputed the following SHA-256 values and matched all four against `LOCAL_FACTOR_VERIFICATION.json`. The two recorded Lean exit codes are zero. I parsed all five printed axiom lines from the two logs and compared them to the corresponding five lists in the verification record. Every list is exactly `propext`, `Classical.choice`, and `Quot.sound`. The reviewed sources contain no proof placeholders, new axioms, or unsafe declarations. I inspected pinned mathlib's local-ring definition, residue-field map and Krull-dimension invariance. This review used the archived kernel-run evidence without starting a second Lean run.

| File | SHA-256 |
| --- | --- |
| `LocalFactors.lean` | `6f6389e54fa582fec018328a57df0e078fce80d56595b09b89dc431e45d9f5e0` |
| `FactorInvariants.lean` | `ff69d65a97268156100650a3c2f5d7e33b54e40af6cf2cc57fe38b5ae584e771` |
| `object-check.log` | `871891c786acac7068f4a2badb876b58cefbb1056dfe6de3be52f61e189124ef` |
| `invariants-check.log` | `275b67a811d2f107bcd39c05f15e5a7ec326b417de12ce9a3f495f7699256429` |

The record identifies Lean 4.33.1 at commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6` and mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`.
