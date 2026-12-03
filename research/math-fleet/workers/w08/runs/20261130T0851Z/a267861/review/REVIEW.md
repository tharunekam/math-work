# Independent review: A267861, finite obligation H1

**Verdict: PASS for the exact mathematical statement, all 1,000 witness identities, complete candidate source, literal guard and supplied original static-lint evidence. Actual hosted Lean compilation and its axiom report remain pending.**

This is a new review of an explicit certificate for the existing finite obligation. The reduction and recorded prior finite-verification credit remain **@prathameshnium**; the parent statement's formalization credit remains **@Interne52105110**. No novelty or unbounded-conjecture claim is made.

## Exact scope and source binding

The registered obligation is literally

\[
\forall n\in\mathbb N,\quad 1\le n\to n\le1000\to
\exists t,u,v,w,x,y,z\in\mathbb N,
\quad t\le1\ \land\ u\le v\ \land\ 0<v\ \land
\quad n=2t+u^4+v^4+2w^4+3x^4+4y^4+6z^4.
\]

Both endpoints 1 and 1000 are required. Zero is excluded by `1 ≤ n`; indeed the positive fourth-power term `v^4` prevents a zero representation. Only v is required to be positive. Every other variable may be zero, t may be 0 or 1, and the ordering u ≤ v is part of the conclusion. The equality has exactly the stated weights and exponents, with no division or rounding.

The pinned source bytes in `a267861_reconciliation/` match the author's source copies. They were admitted at commit `a2e84e16313577c6f3c368337a65aff55477d991`; the controller-authenticated refresh to `928164636c735a5132ef08cec16ae0d8703d8386` changes only four unrelated proof leaves and preserves these sources and checker/catalogue inputs. The latter is the statement/reduction pin, not a proof-source commit S. This review freezes the candidate by its exact bytes below; a future S binding must be recorded separately.

| Source | Bytes | SHA-256 | Git blob |
| --- | ---: | --- | --- |
| Reduction | 1169 | `adb12553185ecc5a58c04a81c7f602fe802589abeadcee2b06c54a3cbc855552` | `4d38beda0ec0541fc844319e9b2cdffd5c7787d3` |
| Parent statement | 1225 | `71297fc6f9a05474367b0df8655c3b45745ed1d62a65aacbb6fa1d07c6a6893c` | `538ae6dfd9aeca1d9673fa40b5088e7de5a2a5b8` |

The parent statement still contains its placeholder. H1's definition does not invoke that parent theorem, and this candidate supplies its own concrete witnesses. The actual hosted axiom audit remains necessary to establish the compiled declaration's dependencies.

## Frozen candidate and full-source inspection

| Artifact | Bytes | SHA-256 |
| --- | ---: | --- |
| `a267861_finite/proof.lean` | 61377 | `ec766b9c6608b2346b7934db1af64f298faf56053679c0a325261043244e5cdd` |
| `a267861_finite/witnesses.json` | 126798 | `97658e84cc0490355cf6aecd508b2085c3813a55e44b39954eab7176d6f5b60a` |
| `a267861_finite/literal_guard.lean.txt` | 236 | `1c77a66829159c98c3bff8a9d181ca64fa958677ea217249ba0a1ab1db0fba7f` |

The proof's Git blob is `1c6f715ec85b7a8e9df0353e81bf1a86770363da`. It imports the exact reduction, declares only `OMA.solution : OMA.R_oeis_a267861_R1.H1`, introduces n and the lower/upper bounds, and uses `interval_cases n`. There are exactly 1,000 ascending branches, each an explicit seven-tuple followed by ordinary `norm_num`. I reconstructed the entire file byte-for-byte from the inspected header and independently checked rows, so this check covers all branches and excludes additional hidden declarations or altered suffix code.

The literal guard expands all quantifiers and side conditions and ends with `_root_.OMA.solution`. Its type is identical to the pinned H1 body after removal of formatting whitespace only. No hypothesis, endpoint, coefficient, positivity condition or ordering condition has changed.

The only resource settings are finite theorem-scoped `maxHeartbeats 4000000` and `maxRecDepth 4096`, each using `in`. They enlarge resource limits without bypassing proof checking; no unlimited setting, native evaluator, admitted proof or new axiom appears in the reconstructed source. Both existing credits appear in the source header.

## Independent arithmetic method and result

The author enumerates complete tuples lexicographically. This review independently multiplies six finite generating polynomials, truncating degrees above 1000:

\[
(1+X^2)
\left(\sum_{v=1}^{5}\sum_{u=0}^{v}X^{u^4+v^4}\right)
\left(\sum_{w=0}^{4}X^{2w^4}\right)
\left(\sum_{x=0}^{4}X^{3x^4}\right)
\left(\sum_{y=0}^{3}X^{4y^4}\right)
\left(\sum_{z=0}^{3}X^{6z^4}\right).
\]

These bounds are complete: `6^4 = 1296`, `2·5^4 = 1250`, `3·5^4 = 1875`, `4·4^4 = 1024`, and `6·4^4 = 1536` each exceed 1000, while all summands are nonnegative. Truncation cannot remove a contribution to a smaller degree.

Exact integer convolution gives a positive coefficient at every degree 1 through 1000, with minimum 1 and maximum 27. The degree-zero coefficient is zero. The first ten counts are `1,1,2,3,3,4,5,5,5,6`, matching the supplied statement's initial sequence values. Reverse-factor reconstruction supplies a valid seven-tuple for every n. **588 of these reconstructed witnesses differ from the author's witnesses.** Every author tuple was separately checked by repeated integer multiplication for its fourth powers, all natural-number conditions and exact equality.

The author's endpoint witnesses are:

- n = 1: `(0,0,1,0,0,0,0)`, giving 1.
- n = 1000: `(0,0,5,2,3,1,2)`, giving `625 + 32 + 243 + 4 + 96 = 1000`.

The independent reconstruction instead gives `(0,1,1,4,0,0,3)` at 1000, giving `1 + 1 + 512 + 486 = 1000`.

The reproducible review scripts and complete records are `independent_enumeration.py`, `INDEPENDENT_ENUMERATION.json`, `verify_candidate.py` and `CANDIDATE_CHECK.json`. They do not import or execute the author's generator and do not run Lean.

## Original static lint and remaining acceptance gate

The supplied `LINT.json` reports exit-success semantics (`ok: true`, no errors) for the exact canonical path, problem, H1 declaration and reduction. `LINT_BINDING.json` records exit 0 and the same candidate SHA. I inspected the reproducible staging script: it reads the exact original lint Git blob `914bb07844255fbc60d56444be5cb9542ddf0823`, checks each source/data Git blob, stages the exact proof, and invokes the unchanged lint normally. Complete data files are exposed through sealed memory files because of limited disk space; neither checker nor catalogue content is rewritten. The local original lint bytes independently hash to `6dcf3edf50353063d982d6f9b54bdfa86bb8ef4772e8df2d0a86ec09302348ee` and explicitly permit the two scoped numeric resource options. I did not rerun lint.

The remaining verification is an actual hosted run of the unmodified official checker against this frozen proof source, with the root-qualified exact target guard, successful compiler/checker exits, pinned environment and allowed transitive axioms. This review makes no runtime, PR, merge or coordinator-acceptance claim. The separate H2 for n > 1000 and the unrestricted parent conjecture remain unresolved by this finite certificate.
