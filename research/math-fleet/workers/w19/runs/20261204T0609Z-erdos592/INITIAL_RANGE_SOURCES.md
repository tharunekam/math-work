# Exact prerequisites for the initial ordinal interval

The intended result is `Ramsey β ↔ β=0 ∨ β=1 ∨ β=2 ∨ β=ω ∨ β=ω²` for
countable β strictly below ω³, where `Ramsey β` is the canonical diagonal
partition relation at ω^β with blue target three. It makes no assertion at
the first three-summand exponent β=ω³. A prior worker reported a similar
partial result, but that bundle has not been recovered; this draft uses the
individually identified sources and the actual pinning construction here.

## Positive examples

- β=0,1: `W19SmallRamsey`, verified by the native pinned compiler and seven
  standard-axiom audits. The zero case uses a singleton. The one case uses
  the triangle-free neighborhood dichotomy and a direct finite-avoidance
  construction, then proves the infinite independent subset has type ω.
- β=2: `W19Specker`, adapted from @TheWaler's accepted
  `proofs/Erdos590.erdos_590.variants.two.lean`. Original acceptance and
  current-license provenance are in `attribution/specker-reference/`.
- β=ω: the retrieved accepted finite-cardinal proof in
  `lefttosolve2/open-math-agents`, commit
  `cee0a6c644be72d5a27c43f1c6a17e1dde067a92`, file
  `proofs/Erdos590.erdos_590.variants.finite_cardinal.lean`, Git blob
  `f0e4f908e2321e6538488fcb6c9379f26f25f0ee`. It proves the stronger
  conclusion for every natural blue target, using Milner–Larson's
  argument. `W19ChangPositive` retains its proof bodies and replaces the
  target-file import and final OMA wrapper with an independent named theorem.
  The original source has no author byline; credit is retained for the
  upstream contributors and named mathematical authors. The Apache-2.0
  repository license at that commit was previously retrieved and preserved.
- β=ω²: @aliuyar1234's accepted `proofs/Erdos591.erdos_591.lean`, commit
  `618a8ba165fb9d0097808c5bf546444d1790f289`, including the complete
  triangle construction. `W19SchipperusTwoPositive` exports the actual
  all-universe `ramseyOfPositiveOpening triangle` proof under a distinct
  name. It does not invoke the canonical placeholder declaration. The
  source is not being used to infer other diagonal relations by embedding.

The formal-conjectures 590 file also links PLBY's 4.33.0 reconstruction,
commit `1268917deaaaa0d674f651287027baa26cea9920`, source blob
`f701aea75f8367a492abf7a415b13c20f4eabd4a`. That source locally defines
its own partition predicate. Its pinned root had no `LICENSE` file. No
part of that source was copied into these worker modules; the accepted
OMA finite-cardinal proof above uses the canonical predicate directly.

## Negative direction and arithmetic

For β≥3 outside the additive principal ordinals, the intended proof uses
`W19ClassBNegative.countable_ClassB_negative`. This is the actual
Galvin–Larson pinning-map construction plus the Specker countergraph, not
an assumption that the named literature statement holds. Its fresh module
checks are incomplete, so the initial-range theorem is a draft too.

If β≥3 is principal, β=ω^γ. The strict initial-range bound implies γ<3
by strict monotonicity of ordinal exponentiation in its exponent. Thus
γ=0,1,2; γ=0 gives β=1 and is already in the list. The other two are the
two exact accepted positive instances above. `W19InitialRange` writes
this case split explicitly and retains the original countability premise.

All extracted sources are attributed, and the final checker must still
verify the exact complete root theorem before any submission. The source
audit finds no forbidden proof token in the three new modules; that is not
a compilation result. The milestone explicitly separates checked helpers
from these fresh proof ports and the unfinished full classification.
