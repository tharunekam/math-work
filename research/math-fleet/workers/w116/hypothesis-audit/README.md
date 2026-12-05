# Finite-16 packet and premise audit for W116

Under the registered packet law, the two signs `g 6 7 9 = true` and `g 6 8 9 = false` are equivalent to the registered four-sign pattern. The four specific W116 proof bodies also discard the hypothesis `mono false 5`. This note records proof dependencies of the finite two-positive-sign case of Erdős 107 and makes no literature priority claim.

## Central signs

Write `(A,B,C,D) = (g 6 7 8, g 6 7 9, g 6 8 9, g 7 8 9)`. Specializing the packet law at `6 < 7 < 8 < 9` gives

```text
(A=B ∧ B=C) ∨ (A=B ∧ C=D) ∨ (B=C ∧ C=D).
```

When `B=true` and `C=false`, the first and third alternatives contradict `B≠C`. The middle alternative gives `A=true` and `D=false`. Conversely the two middle signs are projections of the four-sign assumption. This permits the replacement in any finite-16 implication that retains the packet law and carries the same additional hypotheses and conclusion.

The outer pair alone permits more than one pattern. The globally valid packet coloring `g a b c := decide (a = 6)` gives `(true,true,true,false)` and always satisfies the first packet alternative. The coloring `g a b c := decide (c = 8)` gives `(true,false,false,false)` and always satisfies the third. These witnesses concern the packet law alone.

The independent Lean file proves the general unequal-middle implication, the finite-16 equivalence, replacement in an arbitrary implication, and the two global examples. On the pinned native 4.33.1 compiler, the first result used no axioms. The other four used only propositional extensionality. The four copies of the packet predicate in the submitted reduction match the independent predicate after whitespace normalization. All four central sign blocks also match. [Lean source](CentralPacket.lean)

## The false five-point witness

The leaf theorem in each accepted file introduces the hypotheses as `intro g hp hno5 _ hno6 hcent hflank hsign hpivot`. The anonymous fourth binder occupies the `mono false 5` slot. The four proof bodies turn `¬ mono true 5` and `¬ mono false 6` into forbidden-chain clauses using the packet assumption. They turn the negation of the joined-chain conclusion into two further forbidden configurations, then pass these four conditions, the packet law and ten fixed signs to `core_false`. The chain arguments, certificate verifier, and certificate soundness theorem require no positive five-point false-color witness. The submitted reduction itself passes the original witness to each registered case when it splits on the final two pivot signs.

The original formal statements and their accepted proof files are pinned to the submitted five-file batch. [Fork commit](https://github.com/tharunekam/open-math-agents/commit/37d2b9048521ac00ac77a6b6ef202e8cb89cb3e8)

## Packed certificate inputs

The counts come from decoding the rule and hint tables of the four exact files. A source digest check precedes decoding. Every retained original clause occurs among the encoded unit-propagation hints. A reference reports use in that particular certificate. Determining whether a hypothesis is mathematically necessary requires a different argument.

| Case | Packet clauses | Exclude true 5 | Exclude false 6 | Deny joined (4,4) | Deny joined (5,3) | Fixed units | Total original clauses |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| H1 | 418 | 452 | 516 | 579 | 655 | 10 | 2,630 |
| H2 | 520 | 515 | 520 | 695 | 613 | 10 | 2,873 |
| H3 | 557 | 438 | 594 | 621 | 758 | 10 | 2,978 |
| H4 | 527 | 445 | 623 | 631 | 779 | 9 | 3,014 |

H1, H2 and H3 each retain the unit `D=false` and cite it five, six and one times, respectively. H4 omits this unit. All four retain the unit `A=true`. The equivalence supplies both signs even where an existing table uses them as separate inputs. The static checker reconstructs all ten fixed-unit counts and their individual hint-reference totals. [Independent decoder](inspect_sources.py)

## Attribution

The case reduction and its fixed signs come from @paulogeyer. The submitted W116 sources credit @bajisci for the chain lemmas and colex indexing. In the credited sibling, `packet_middle` at lines 1362–1366 derives both middle signs from **equal** outer signs. The same sibling drops its false five-point witness when introducing its final theorem at line 1643. The elementary observation above instead specializes the packet disjunction to **unequal** middle signs. [Parent reduction PR #168637](https://github.com/lefttosolve2/open-math-agents/pull/168637) · [Sibling PR #177692](https://github.com/lefttosolve2/open-math-agents/pull/177692) · [Immutable sibling source](https://github.com/lefttosolve2/open-math-agents/blob/7aef0e461ec16b0d73796db8759a35dec73cdb99/proofs/Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H1.R1.H4.lean#L1362-L1366)
