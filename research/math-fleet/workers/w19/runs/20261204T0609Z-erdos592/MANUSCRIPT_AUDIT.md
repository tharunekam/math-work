# Audit of Jiang's posted first-three-summand manuscript

Source: Haojia Jiang, *The First Three-Summand Case of Erdős Problem 592*, dated 2026-12-03, https://github.com/noneNAME114/erdos592-three-summand at commit `99e67ee8c51297e17c3aad93aecd158114a76158`. Local PDF `noneNAME114-three-summand.pdf`; searchable extraction `.txt`.

This audit concerns what is established by the posted text. It does not refute the claimed Ramsey relation, which remains a plausible positive target. It does show why the manuscript cannot currently be used as a proved input to Lean formalization.

## 1. Missing simultaneous extension inference

The proof rests on Theorem 4.6 (EXT), PDF p12. Its J1 case means Architect moves in both games through the same newly created node. Lemma 4.3, pp11–12, argues from separate bounds `|Fᵢ| ≤ a` and `|Fⱼ| ≤ b`, chooses a large shared maximum, and assigns lower/upper nonmaximum blocks. This establishes enough space for two finite sets if they may be freely selected. It does not prove that their required oscillation partitions can both arise from a single common three-tree arrangement, with the actual game clocks and fixed past labels preserved.

The manuscript itself identifies exactly this inference in §7.3, p21: separately satisfiable prescriptions must be jointly satisfiable. It says this follows in W₃ from reduction base cases within Theorem 4.6. The actual proof of Theorem 4.6 contains no configuration enumeration, reduction, or base cases depending on the labels 3, 2, 1. It merely invokes the J0/J1/J2 trichotomy, the generic construction of Lemma 4.3, and the nesting/coincidence remarks. Consequently the claimed height-three joint compatibility theorem is not supplied.

This is a substantive gap, because the same generic allocation argument would apply at W₄, where the source gives an explicit negative partition relation. §7.3 acknowledges no explicit failing W₄ state or counterconfiguration is produced. A proposed diagnostic explanation does not repair the missing W₃ proof.

## 2. Arbitrary serialization conflicts with source game causality

Lemma 4.1, p10, permits the steps of a stage in any tree order, based on each tree's next local position remaining unchanged. In the actual Schipperus game, source TeX lines around 1012–1016, moving from one tree to the other is permitted only after a distinguished terminal or the last terminal. Local focus identity and global readiness are different properties.

For a synchronous construction satisfying S1, each shared node is focalized with both pair-specific labels when created. Each incident pair game must therefore actually be at that tree. Consider the three pair-game active sides as the directed tournament `A→B`, `A→C`, `B→C`, where the source of an edge is its active side. Only A can supply a simultaneous event. B has a perfectly well-defined next local focus but is not active in AB; moving there would not extend a legal AB transcript. Thus local-focus invariance alone cannot justify arbitrary serialization.

The same issue can become a deadlock after a cut: switching only AC from that tournament yields the directed cycle `C→A→B→C`. No synchronous vertex is then active in both its games. A proof must prevent the problematic switch order, or explicitly support delayed second labels and prove their later viability. The posted state conditions and quota accounting do neither.

## 3. Legality versus eventual correctness

Lemma 4.3 derives forced-set capacity from the claim that a smaller Architect answer would be illegal in the relevant pair projection. The source distinguishes legal choices from winning correctness of the final induced partitions. To use winningness here one must show that the current partly shared data embed into a possible continuation of that exact pair game. That embedding is part of the missing simultaneous realizability obligation; it cannot be assumed from a numerical demand/capacity inequality.

Likewise, Lemma 5.2's birth guarantee for prescriptions appeals to legality of each strategy answer separately. Even if every separate prescription has sufficient local capacity, this does not construct a compatible common arrangement or prove the global clock conditions. One prescription's future cuts can block another's required order without violating either local inequality.

## 4. The measure is useful but does not establish progress

The finite multiset measure in §6 is a reasonable termination argument conditional on a legal step: filling a slot at rank r creates finitely many slots only at rank r−1. This fact is uniform in every finite tree height and consequently cannot provide the missing height-three-specific extension theorem.

Witness supply in Lemma 5.3 iterates EXT and preservation to obtain a completion. Therefore it cannot make up for the absent extension proof. The exposition alternates between S3 as an existential completion invariant and as the weaker local E/Q facts. To eliminate circularity formally, one would need independently defined local states, a proved total extension operation preserving those states, and a proof of the final partition equality. These obligations remain after all references to a witness completion are removed.

## 5. Scope and attribution

Even if the first-case proof were repaired, its stated conclusion is only γ = 3. Section 7.1 explicitly leaves the limit-ladder compatibility required for arbitrary three indecomposable summands unresolved. It would not by itself justify `OMA.answer` for full Erdős 592.

The companion Lean repository `noneNAME114/erdos592-lean` at `2deb47dd5592061ad0dda1869d762cb958a96839` presently contains groundwork, not this extension proof. Its three-summand propositions are definitions; its verified lemmas do not imply the claimed main theorem.

The useful research lesson is to formalize the actual three-game readiness and joint tree compatibility before investing in a large generic quota framework. The accepted Erdős 591 `Weave`/`Script` machinery already makes the switch discipline explicit and supplies the appropriate starting interface.
