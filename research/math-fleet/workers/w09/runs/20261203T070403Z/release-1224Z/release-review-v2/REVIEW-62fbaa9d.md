# Independent review of MO 121687, release 62fbaa9d

**Official result: rejected.** The whole-file checker exited with code 1 at 12:07:44 UTC on 2026-12-03 after 205.452 seconds. The receipt identifies the 514,082-byte proof with SHA-256 `62fbaa9dace0c627589baea672890b55f2d4de2733541bfd7b3601471d66b587`. Its three reported unsolved goals are at lines 2184, 2187 and 2188, in `aeval_elem` and `mixture_subst`. The simplifier produces `bind₁` expressions where the induction hypothesis and profile lemma use `aeval`. The previous comparison-notation errors are absent from this verdict. No successful final axiom check is established for these bytes.

## Registered target and trust boundary

I compared the source statement, the archived original question in the intake record, the local `RootStatement`, and the final guard. The quantifiers range over every natural dimension at least three and every monomial exponent vector. The cumulative substitution includes every index up to and including the current index. The factor of one half multiplies each factor inside the product, as in the original question. Trimming the leading indentation makes the registered proposition and the local proposition byte-identical. Their SHA-256 is `7b64b61d8e0e46784b8843b3a369102371ce0ad8ddc2157f24741c40a9151e39`. The prerequisite bytes give Git blob `02d87847b946ca29d76e209a5e2dbc47a0b9c3a7`.

The submitted source mentions the registered statement module only in its import and its final type guard. The proof term for `OMA.solution` names the locally established `MO121687.Full.coefficient_inequality`. The R1 implication is separately defined in its own namespace and receives both rounding proofs. The helper that introduces a polynomial order constructs it from the actual coefficients and proves the order equivalence. I found no added axioms, admissions, native evaluation, metaprogramming commands or replacement notation. The settings affect recursion depth and heartbeats only. The archived statement's placeholder makes the final dependency audit important even after successful elaboration.

## Flattening and case coverage

I checked the hash of every selected module and compared its declaration lines with the corresponding archived v1 block, excluding comments, blank lines, imports, diagnostic axiom prints and numeric option directives. All 229 matched. The reachable import graph from `RootComplete` contains all 229 modules and 492 project import edges, each pointing to an earlier module. All module sections and namespace scopes close. Comparing the archived v1 and frozen v2 files character by character gives 363 spaces added after `≤`, 213 after `<` and 21 after `>`. There are no other changes.

| Dimensions | Route through the submitted proof |
|---|---|
| 3 | Direct expansion and positive rational scaling in `three_nonneg`. |
| 4 | The four-input endpoint handles the full rounded inequality. The auxiliary three-level endpoint follows by substitution. |
| 5–39 | Merging stops at two exterior inputs. The three-level endpoint dispatcher supplies every dimension 5 through 39, and the terminal substitution restores arbitrary ordered inputs. |
| 40 and above | Merging reaches the diagonal, closed by `mixture_diag`. The argument includes zero or one exterior input. |

The merge splits its baseline into zero and one after proving it is below two. For baseline zero, group size at least 40 and the dense range have direct proofs. The remaining range splits at dimensions 228/229. On the finite side, the closed moderate inequality and its strict complement are exhaustive. The complement produces an in-bounds active record with a proved license, then consumes its packed core and outside-cap checks. Thus the default in the record lookup cannot supply a missing record. The unbounded side covers group sizes 2–10, 11–14 and at least 15. I found no additional hypothesis or uncovered parameter range in that chain. This review did not repeat the numerical certificate computations.

The SHA-256 of the official verdict JSON is `b4d1c2647c3b8468862f80af54604d2375f4c1583f1a0681ba1ac53ff62db5c4`. The corresponding receipt SHA-256 is `f4680931ffb5cabdfd4392b7d4b909c61261824aacf43cdc60cf0bd98e3f8e7a`.
