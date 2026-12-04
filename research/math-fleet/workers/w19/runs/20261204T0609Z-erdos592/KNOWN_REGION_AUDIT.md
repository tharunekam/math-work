# Exact known-region interfaces for Erdős 592

This bounded source and signature audit distinguishes the known regions with checked proofs in this worker branch from the regions still missing. The canonical Formal Conjectures tree inspected here is commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. Accepted source references below are pinned individually. No claim of an exhaustive search of every historical upstream branch is made.

The working predicate is the canonical one:

```lean
Ramsey β := OrdinalCardinalRamsey (ω ^ β) (ω ^ β) 3
```

In particular, the ordinal parameter of `Ramsey` is the exponent β. When β = ω^γ, the red order type is ω^(ω^γ). The parameter called β in Schipperus's paper corresponds to γ here.

## 1. Required interfaces and actual source coverage

All four literature interfaces below must retain `β.card ≤ ℵ₀`. The finite subcases are valid in every ordinal universe without an additional countability premise, because their exponents are natural numbers.

| Interface in the checked frontier module | Required mathematical content | Exact coverage located in Lean |
| --- | --- | --- |
| `hA : ∀ β, β.card ≤ ℵ₀ → ClassA β → Ramsey β` | β = 0, 1, or 2 | The new direct zero/one proof and the accepted Specker ω² port now have clean source builds and axiom audits. `W19Specker.countable_ClassA_positive` supplies this exact interface. |
| `hB : ∀ β, β.card ≤ ℵ₀ → ClassB β → ¬ Ramsey β` | β ≥ 3 and β is not additively indecomposable | The accepted cube countergraph, explicit countable successor/limit pinning maps and checked CNF decomposition together prove this entire interface in `W19ClassBNegative.countable_ClassB_negative`. |
| `hC : ∀ β, β.card ≤ ℵ₀ → ClassC β → Ramsey β` | β = ω^γ, γ has one or two indecomposable summands | Canonical 590 targets cover γ = 1; accepted 591 covers γ = 2. These do not cover arbitrary countable summand exponents. |
| `hE : ∀ β, β.card ≤ ℵ₀ → ClassE β → ¬ Ramsey β` | β = ω^γ, γ has at least four indecomposable summands | No exact accepted full-region source was recovered. The negative half of accepted Larson 118 is at γ = 2 and blue target 5, so it cannot fill this interface. |

`W19OrdinalFrontier.countable_reduces_to_ClassD` takes all four interfaces as proof arguments; its ClassA and ClassB arguments now have checked implementations. Its arithmetic partition of cases does not establish any of these Ramsey assertions. `W19ThreeSummands` supplies the exact semantic shape of ClassD; it supplies no positive or negative verdict.

## 2. Exact canonical targets

In `FormalConjectures/ErdosProblems/590.lean`:

```lean
erdos_590 : OrdinalCardinalRamsey (ω ^ ω) (ω ^ ω) 3
erdos_590.variants.two : OrdinalCardinalRamsey (ω ^ 2) (ω ^ 2) 3
erdos_590.variants.ge_three_false {n : ℕ} (h : 3 ≤ n) :
  ¬ OrdinalCardinalRamsey (ω ^ n) (ω ^ n) 3
erdos_590.variants.finite_cardinal (m : ℕ) :
  OrdinalCardinalRamsey (ω ^ ω) (ω ^ ω) m
```

The main 590 target includes a registered Lean reference to `plby/lean-proofs`, commit `1268917deaaaa0d674f651287027baa26cea9920`, file `src/latest/ErdosProblems/Erdos590.lean`. Its full source was not fetched in this audit. A separate attempted fetch of the OMA `finite_cardinal` submission received HTTP 429, so that submission's contents are not claimed to have been inspected.

In `FormalConjectures/ErdosProblems/591.lean`, the exact conclusion is

```lean
OrdinalCardinalRamsey (ω ^ (ω ^ 2)) (ω ^ (ω ^ 2)) 3
```

Accepted proof: [immutable source](https://github.com/lefttosolve2/open-math-agents/blob/618a8ba165fb9d0097808c5bf546444d1790f289/proofs/Erdos591.erdos_591.lean), credited to @aliuyar1234. Its local source is `research592/Erdos591.upstream.lean`. Its generic game and order lemmas are useful infrastructure, but its final triangle construction is for the fixed carrier `Tree = Word (Word ℕ)`. The conclusion gives γ = 2, not all two-summand γ.

In `FormalConjectures/ErdosProblems/118.lean`, the local predicate `Erdos118.OrdinalRamsey α β γ` specifies the blue clique's **order type** γ. The Larson variant is

```lean
OrdinalRamsey (ω ^ ω ^ (2 : Ordinal)) (ω ^ ω ^ (2 : Ordinal)) 3 ∧
  ¬ OrdinalRamsey (ω ^ ω ^ (2 : Ordinal)) (ω ^ ω ^ (2 : Ordinal)) 5
```

For finite natural blue targets, the order-type and cardinal formulations are equivalent via `Ordinal.card_eq_nat` and `Ordinal.card_type`; this is a small interface conversion, not a new partition theorem. The accepted 118 source at OMA commit `cee0a6c644be72d5a27c43f1c6a17e1dde067a92`, proof Git blob `99e94a13938359545914ead1092596c14d851be5`, was inspected for its exact interfaces. `Larson.negative` proves only the fixed ordinal with blue 5. `Larson.Words.positiveOfCrossBlock` proves the fixed ordinal with blue 3 under its game condition, subsequently discharged by the final architect theorem. No full ClassC or ClassE conclusion occurs in those interfaces. This large source was not duplicated into the working proof modules.

The pinned canonical 592 file itself still has its two original holes and a TODO to add the Galvin–Larson condition. It does not import the missing classification theorem. The ordinal partition library inspected in the same tree contains predicate definitions and equivalences, not the full Galvin–Larson/Schipperus classification proofs.

## 3. The finite negative port

Source: [accepted `ge_three_false` file](https://github.com/lefttosolve2/open-math-agents/blob/cee0a6c644be72d5a27c43f1c6a17e1dde067a92/proofs/Erdos590.erdos_590.variants.ge_three_false.lean).

- Exact Git blob: `122324eafd3928a2afc0166ba1e53b50418ac60d`.
- Exact source SHA-256: `83372909e32abbf21104a1aa3d6373dcae64589ee7a093b3a5d04ee68a18af45`.
- Source credit: original open-math-agents contributors; the retrieved source has no author byline, so no specific author is inferred.
- Exact source, repository Apache-2.0 license, and provenance are in `research592/source-scout/known-region-reference/`.
- Owned port: `W19SpeckerNegative.lean`, with three public audit targets. Current verification status is recorded in `W19_SPECKER_NEGATIVE_DRAFT_MANIFEST.json`, rather than asserted by this note.

The construction realizes ω^n as a finite lexicographic product of lifted copies of ℕ. A fiber-order-type lemma locates sufficiently large successive fibers in every subset of full order type. A triangle-free blue relation uses the first three increasing coordinate partial sums. Every subset of full ω^n order type contains a blue edge. The final proof transfers the graph to the canonical ordinal carrier. Thus the result is an actual negative partition theorem, not a finite-model obstruction.

The port preserves the original proof bodies and changes only imports, namespace, target wrapper, and the canonical `Ramsey` wrappers. This finite countergraph alone gives no transfinite β ≥ ω in ClassB. The separately verified pinning maps transfer the cube countergraph to the rest of ClassB.

## 4. Verified pinning construction for ClassB

Galvin–Larson, *Pinning countable ordinals*, [primary scan](https://www.impan.pl/shop/en/publication/transaction/download/product/100687), defines pinning on printed p357. A map f from A to B is pinning when every subset of A of full order type has an image of full B order type. Such a map is not required to preserve order and is not required to be injective.

Theorem 2 on printed p358 states that, for countable β, ω^β can be pinned to ω³ exactly when β is decomposable and β ≥ 3. The positive direction is Theorem 3, with successor and limit cases in Lemmas 4–6 (pp358–359). Theorem 9, printed p360, states the resulting necessary shape of countable partition ordinals.

A precise sufficient Lean interface for the part currently needed is:

```lean
∀ β : Ordinal.{u}, β.card ≤ ℵ₀ →
  3 ≤ β → ¬ IsPrincipal (· + ·) β →
  ∃ f : (ω ^ β).ToType → ((ω : Ordinal.{u}) ^ 3).ToType,
    ∀ S : Set (ω ^ β).ToType, typeLT S = ω ^ β →
      typeLT (f '' S) = (ω : Ordinal.{u}) ^ 3
```

The worker module `W19ClassBNegative.countable_ClassB_pins_cube` proves the pinning interface, and `countable_ClassB_negative` pulls the verified Specker blue graph back along that map. A triangle in the pullback would produce a triangle in the target; a full-type independent set would give an independent image of type ω³. These are verified constructions, not additional hypotheses. See `PINNING_CONSTRUCTION_PLAN.md` and the final two-declaration audit under `lean-verifier/results/W19ClassBNegative/`. An order embedding into or out of the source would not establish the pinning property.

## 5. Exact additional obligations for Classes C and E

Schipperus, *Countable partition ordinals*, [primary TeX](https://users.math.cas.cz/~jech/library/schipperus/countable.tex), DOI `10.1016/j.apal.2009.12.007`, states the countable one/two-summand positive theorem in the introduction and proves it after the representation, Ramsey dichotomy, and simultaneous-game construction. In the retrieved TeX the final positive statement occurs near lines 2113–2134. Its parameter β is our γ. Thus even one indecomposable summand ω^a for arbitrary countable a requires the transfinite tree/ladder construction; γ = 1 or 2 is not enough.

The Negative Results section states the three different finite-clique bounds near lines 2144–2159: two summands fail at blue 6, three summands fail at blue 4, and four or more summands fail at blue 3. Only the last line fills ClassE. The explicit four-level obstruction pattern appears near lines 2365–2387. Formalizing that finite pattern alone still leaves the theorem that every subset of full ordinal type realizes the pattern, as well as the reduction from arbitrary countable γ with at least four summands. Those are essential parts of the ordinal negative result. `FREEDOM_LEMMA_REVIEW.md` identifies a counterexample to an unrestricted auxiliary extraction lemma in the archived TeX; it does not refute the journal partition theorem.

The accepted Larson negative-at-5 theorem and the computational height-four schedule obstruction do not discharge ClassE. Likewise a failure at blue 4 in the three-summand class does not decide the required blue-3 question.

## 6. Search and provenance limitations

Local `rg` inspection of the pinned Formal Conjectures and Mathlib ordinal/cardinal files found no general pinning theorem or full ClassB/C/E partition classification. GitHub code search returned no results even for the exact canonical predicate name that is visibly present in the retrieved sources; those empty results are unreliable and are not used as evidence of absence. Broader API searching stopped after HTTP 429.

The earlier reported `Erdos592Partial` bundle by @pt50e071-cmyk has not been recovered byte-for-byte or independently checked in this run. Its reported classification and negative results therefore remain leads, not reusable verified prerequisites. Jared Wilder's licensed framework proves ordinal arithmetic and conditional reductions, while taking the relevant literature results as explicit proof hypotheses; it supplies no missing Ramsey theorem by itself.
