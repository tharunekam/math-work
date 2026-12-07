# Formalization dependencies for the symmetric-group count

The mathematical note proves an all-degree theorem. Its natural Lean proposition is the following design target. The canonical statement and its definitions still require comparison at the project's pinned revision.

```lean
∀ n : ℕ, 0 < n →
  Nat.card (Subgroup (Equiv.Perm (Fin n))) < 2 ^ (n ^ 2)
```

The type inside `Nat.card` counts individual labeled subgroups. If the registered question instead asks whether there exists an \(n<94\) with a strictly larger count, its negation requires only \(s_n\le2^{n^2}\) for \(0\le n<94\). The equality \(s_0=1\) matters for that translation. In that case set \(D=93\) below and omit the large-degree theorem. For the all-degree result set \(D=511\).

## Available infrastructure

Published Mathlib documentation identifies `SetLike.instFinite` for subobjects of finite types, `Fintype.card_perm` for the factorial count, and `Nat.card_le_card_of_surjective` for counting from a finite cover. The subgroup map under a homomorphism and `Subgroup.MapSubtype.orderIso` relate subgroups of \(M\) to ambient subgroups contained in \(M\). [Set-like finiteness](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Data/SetLike/Fintype.html) · [Permutation cardinality](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Data/Fintype/Perm.html) · [Finite cardinal inequalities](https://leanprover-community.github.io/mathlib4_docs/Mathlib/SetTheory/Cardinal/Finite.html) · [Subgroup of a subgroup](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Algebra/Group/Subgroup/Ker.html)

Mathlib also documents `IsSolvable`, `Group.isSolvable_of_ker_le_range`, `MulAction.IsPreprimitive`, blocks, and the orbit–stabilizer equivalence. The documented regular wreath product uses the regular action of the top group. Pyber's decomposition needs the permutation wreath product with base \(P^\Omega\), where the top group acts on its given set \(\Omega\). The general block construction and its conjugacy classification still need an exact library match or a proof. [Solvable groups](https://leanprover-community.github.io/mathlib4_docs/Mathlib/GroupTheory/Solvable.html) · [Primitive actions](https://leanprover-community.github.io/mathlib4_docs/Mathlib/GroupTheory/GroupAction/Primitive.html) · [Blocks](https://leanprover-community.github.io/mathlib4_docs/Mathlib/GroupTheory/GroupAction/Blocks.html) · [Orbit–stabilizer](https://leanprover-community.github.io/mathlib4_docs/Mathlib/GroupTheory/GroupAction/Quotient.html) · [Regular wreath products](https://leanprover-community.github.io/mathlib4_docs/Mathlib/GroupTheory/RegularWreathProduct.html)

## Missing proof obligations

No exact declaration for the substantive inputs in the following table was identified in the public Mathlib documentation searched. That is a documentation result, not an exhaustive check of the pinned environment. The statements are interfaces for this proof, and several are deliberately weaker than the published theorems. [Mathematical note and original theorem citations](subgroup-theorem-note.md)

| Input | Proposition sufficient for the formal proof |
|---|---|
| Aschbacher–Guralnick generation | For each \(19\le n\le D\) and \(H\le S_n\), there exist \(g\in H\) and solvable \(K\le H\) with \(H=K\vee\langle g\rangle\), as ambient subgroups. The general published theorem covers all finite groups. Finite generation alone supplies no such solvable part or one-element remainder. |
| Primitive census | For each \(2\le d\le D\), give a finite family of at most \(2^{d-2}\) subgroups of \(S_d\) such that every primitive solvable \(P\le S_d\) is conjugate to a member. Duplicate representatives are harmless. |
| Pyber's structural coverage | Every maximal transitive solvable subgroup is conjugate to the imprimitive wreath product from some ordered list of primitive solvable factor classes, with the degrees multiplying. Every maximal solvable subgroup is conjugate to a direct product of these transitive factors on its orbits. The constructions must respect factor conjugacy. This yields a cover of maximal solvable classes of cardinality at most \(3^{n-1}\) by the recurrence in the note. A directly certified cover of that size could replace both structural and primitive-census inputs. |
| Dixon and Fusari–Spiga | Dixon gives \(\lvert M\rvert^3\le24^{n-1}\) for solvable \(M\le S_n\). Fusari–Spiga gives \(\lvert\operatorname{Sub}(G)\rvert<c\,2^{(\log_2\lvert G\rvert)^2/4}\), \(c<8\), for finite \(G\). Their joint, integer-only interface is \(\lvert\operatorname{Sub}(M)\rvert^{81}\le8^{81}2^{49(n-1)^2}\) for each maximal solvable \(M\le S_n\) and \(19\le n\le D\). A proof of that restricted inequality suffices. |
| Small labeled counts | It suffices to certify \(s_n<2^{n^2}\) for \(1\le n\le7\) and \(s_{18}<2^{64}\). Embedding \(S_n\) in \(S_{18}\) by fixing the remaining points covers \(8\le n\le18\). Exact values through 18 supply more than this proof needs. |
| Large degrees | For the all-degree theorem, an integer form of Ballester-Bolinches–Esteban-Romero–Jiménez-Seral, Theorem 17, is \(s_n^6\le24^{n^2-1}(n!)^{12}2^{102n}\) for \(n\ge512\). One needs a proved instance or a different uniform large-degree argument. |

## What a census certificate must establish

For the primitive input, a generator list and its length establish only a candidate family. A verified upper bound requires a **coverage theorem** quantifying over every primitive solvable subgroup of the given degree. One possible certificate enumerates branches of a mathematically exhaustive classification, proves that all primitive solvable groups enter some branch, and attaches checks showing that each terminal branch maps to a listed group up to permutation conjugacy. Only the selected degrees and the stated upper bounds are needed. The published total of 24,558 and library commands that return it cannot supply the coverage proof on their own.

For labeled small-degree counts, a certificate based on class representatives must establish coverage and then count the number of labeled conjugates. A verified upper bound can use the sum of certified upper bounds for the orbit sizes, including duplicates. For exact totals one would additionally prove pairwise nonconjugacy and compute \([S_n:N_{S_n}(H)]\) for every representative. A certificate based on a different surjection onto all labeled subgroups could bypass normalizers entirely. An exhaustive powerset of \(S_{18}\) is finite but has \(2^{18!}\) elements, so it is no practical fallback. Checking the arithmetic of a printed total certifies only that arithmetic.

## Implementation order and completion criterion

1. Read the pinned target, expand its definitions, and establish the equivalence to the corresponding statement about `Subgroup (Equiv.Perm (Fin n))`. Search the local pinned toolchain for declarations at the exact interfaces above. Public documentation is version-dependent.
2. Build the conditional counting lemma. Its source consists of tuples \((i,\sigma,L,g)\), with \(i\) a maximal-solvable representative, \(\sigma,g\in S_n\), and \(L\le \sigma M_i\sigma^{-1}\). Map to the ambient subgroup \(L\vee\langle g\rangle\). The generation and coverage theorems give surjectivity. The two permutations account for the two distinct factorials. Prove the recurrence and final arithmetic once against these explicit hypotheses.
3. Resolve the substantive hypotheses before packaging a solution. In the bounded version, the main outstanding work consists of generation, maximal-solvable coverage, an upper bound inside each maximal solvable subgroup, and small-degree coverage. In the all-degree version the uniform large-degree theorem is a separate dependency. A verified specialized bound may replace a more general theorem if it implies the same interface.
4. Only an unconditional theorem at the pinned proposition with discharged hypotheses and an admissible axiom report would constitute a complete formal proof. A conditional wrapper, an external census log, and a numeral comparison are independently useful intermediate artifacts. None supplies the missing group theory. No Lean invocation or repository operation was part of this plan.
