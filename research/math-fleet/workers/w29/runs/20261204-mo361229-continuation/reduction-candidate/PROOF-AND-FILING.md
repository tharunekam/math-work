# Profinite completions of finite-type integer algebras

The registered assertion asks whether an abstract ring isomorphism between the profinite completions of two commutative rings of finite type over the integers transfers the integral-domain property from the first ring to the second. The root verification file uses this exact direction and assumes neither completion map continuous. Applying the same implication to the inverse isomorphism gives the converse.

## Mathematical argument

In a reduced ring, a unique minimal prime makes the zero ideal prime. The proof recovers reducedness and then establishes uniqueness of the minimal prime separately in positive characteristic and characteristic zero. The completed local factors match closed points and their residue fields and dimensions. This gives global counting identities, even though the original abstract completion isomorphism need not arrive with a distinguished embedding of the original rings.

In positive characteristic one works over the full field of constants. A primitive monic model with a generically absolutely irreducible plane section gives the needed count on finite extensions. After lower-dimensional boundaries are removed, each component contributes its leading term. Passing to extensions that accommodate the constant fields accounts for periodic behavior. Two distinct minimal components would contribute more than the integral source allows.

In characteristic zero, dimension one is supplied by the number-field case. In higher relative dimension one passes to an integer open with uniform closed local dimension. The algebraic constants of its fraction field form a number field. A primitive equation and a generic plane section over this field give, after clearing denominators, a monic equation over an integer localization of the number ring. Its quotient has the original function field. The two affine models therefore have isomorphic nonempty principal opens. Comparing local dimensions on the common chart identifies the number of relative variables.

For the integral model, the finite-field point estimate after normalization has error bounded by a constant times the inverse square root of the field size, over all residue characteristics outside finitely many rational primes. The degree of the monic polynomial bounds all fibers. Grouping closed points by their residue fields and applying the number-field prime-ideal asymptotic gives leading coefficient one on every nonempty integer open of the model. Here the normalized point sum in absolute dimension D is the sum over closed points of the residue cardinality to the power −(D+t), divided by log(1/t), as positive t tends to zero. A lower-dimensional boundary contributes zero after a suitable integer localization. This transfers the leading coefficient to an open of the original model. If the target had two components, their disjoint private opens would each contribute leading coefficient one inside a ring whose entire leading mass is one. This excludes a second component.

## Checkable sources and filing order

The research modules and canonical candidates serve different build layouts. The eight-module build checks a single research declaration with the original implication as its type. The registered family expresses that implication through five reductions and nine leaf proofs. The independent composition build applies the nine leaves through those five reductions directly to the original registered type. Each conventional submission below imports its registered parent; the branch contains separate copies of the helper lemmas that each leaf needs. The upstream batch processor checks reductions against the tip present at the start of that phase, and proof files against the tip containing accepted reductions. Consequently nested reductions at different depths are submitted in successive batches. Each batch starts only after the required parent reductions have landed. The scheduling of those batches does not change the original assertion.

| Wave | Upstream input | Purpose |
| --- | --- | --- |
| 1 | `reductions/mo-361229.R1.lean` | Reduce domain transfer to reducedness and uniqueness of the target minimal prime in each characteristic. |
| 1 | `proofs/mo-361229.R1.H1.lean` | Transfer reducedness using the completed local rings and good residue characteristics. |
| 2 | `reductions/mo-361229.R1.H2.R1.lean` | Separate the primitive Bertini chart, the finite-field point estimate and the component argument. |
| 2 | `reductions/mo-361229.R1.H3.R1.lean` | Separate the arithmetic leading-coefficient theorem from its use on the target components. |
| 2 | `proofs/mo-361229.R1.H2.R1.H1.lean` | Construct a primitive monic chart with an absolutely irreducible generic plane section. |
| 2 | `proofs/mo-361229.R1.H2.R1.H2.lean` | Convert the generic plane section into asymptotic counts on finite field extensions. |
| 2 | `proofs/mo-361229.R1.H2.R1.H3.lean` | Use point counts and the completion correspondence to force one target component in positive characteristic. |
| 2 | `proofs/mo-361229.R1.H3.R1.H2.lean` | Use disjoint opens of the target components to force one target component in characteristic zero. |
| 3 | `reductions/mo-361229.R1.H3.R1.H1.R1.lean` | Separate construction of the arithmetic model, its closed-point asymptotics, and birational transfer. |
| 3 | `proofs/mo-361229.R1.H3.R1.H1.R1.H2.lean` | Deduce leading mass one on integer opens from the uniform finite-field estimate. |
| 3 | `proofs/mo-361229.R1.H3.R1.H1.R1.H3.lean` | Transfer the leading coefficient through common principal opens and lower-dimensional boundary bounds. |
| 4 | `reductions/mo-361229.R1.H3.R1.H1.R1.H1.R1.lean` | Separate construction of the common integral monic chart from its finite-field specialization. |
| 4 | `proofs/mo-361229.R1.H3.R1.H1.R1.H1.R1.H1.lean` | Construct that integral chart and its absolutely irreducible generic plane section. |
| 4 | `proofs/mo-361229.R1.H3.R1.H1.R1.H1.R1.H2.lean` | Specialize the generic section and obtain a uniform square-root error away from finitely many primes. |

The adjacent filing-layout.json records the byte size, SHA-256, and exact research source for each file. The upstream merge commits are tracked against these exact bytes.

## Verified theorem and checker evidence

The Lean kernel accepted the unrestricted implication for every pair of commutative rings of finite type over the integers. The input is an abstract ring isomorphism of the profinite completions. The proof imposes no continuity hypothesis. The registered statement and the proof agree definitionally. In the final build Lean checked both the following declarations.

```lean
example :
    (type_of% @_root_.ProfiniteDomain.profinite_completion_domain_transfer) =
      (type_of% @_root_.OMA.S_mo_361229.main) := rfl

example : type_of% @_root_.OMA.S_mo_361229.main :=
  @_root_.ProfiniteDomain.profinite_completion_domain_transfer
```

| Check | Result | Evidence |
| --- | --- | --- |
| Complete theorem with both exact-type checks | All eight modules and the final source compiled in Lean 4.33.1. The axiom reports for the arithmetic mass theorem and the final theorem contain `propext`, `Classical.choice`, and `Quot.sound`. | [Complete proof source](https://github.com/tharunekam/math-work/blob/21f1ac78c89928c128c721899559c900f859e7f4/research/math-fleet/workers/w29/verification-zero-dimension/probe.lean) · [Verified compiler receipt](https://github.com/tharunekam/math-work/blob/3a2a68099953b6c79b8802eac17a74365c9caa9b/research/math-fleet/workers/w29/runs/20261204-mo361229-continuation/receipts/full-domain/47511436407-verified.json) |
| Independent full argument using the same eight modules | The concrete-interface proof compiled and yielded the same axiom reports. Its theorem signature matches the original 210 bytes. | [Independent build](https://github.com/tharunekam/math-work/actions/runs/47506827502) · [Verification](https://github.com/tharunekam/math-work/blob/60d6cb865f8f2a50ccb6f429c3a2da408ac44b6e/research/math-fleet/workers/w29/runs/20261204-mo361229-continuation/receipts/full-domain/47506827502-verified.json) |
| Original upstream checker on the registered submissions | All five reductions and nine terminal proofs passed with their exact registered ancestors. Every hypothesis has a corresponding child and every final axiom report uses the same three standard axioms. | [All fourteen receipts](https://github.com/tharunekam/math-work/blob/61ec80871818b1a7c4881cc6485f5bacdb552ec9/research/math-fleet/workers/w29/runs/20261204-mo361229-continuation/receipts/official-registration/all-fourteen-current-verified.json) · [Source checksums](https://github.com/tharunekam/math-work/blob/0ba55d4eb004dbaa7e7f9fa793b9e81df2222ae4/research/math-fleet/workers/w29/runs/20261204-mo361229-continuation/clean-submission/registered-family.SHA256SUMS) |

The phased upstream publication starts with the root reduction and its reducedness proof. Both passed again in the clean two-file Git tree. The pair entered the signed publisher’s input on December 5 through math-work [PR 296](https://github.com/tharunekam/math-work/pull/296). The other twelve exact files have checked publication packets for the three successive parent reductions. [First clean check](https://github.com/tharunekam/math-work/actions/runs/47503398091) · [Follow-up packets](https://github.com/tharunekam/math-work/tree/e746ce0213d9f3493a80f541c73ee2316fa5e608/research/math-fleet/workers/w29/runs/20261204-mo361229-continuation/clean-submission)
