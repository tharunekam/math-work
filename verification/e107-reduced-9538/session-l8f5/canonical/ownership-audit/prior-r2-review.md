# E107 canonical R2 packaging review

Session: sess-20261211-2243-7759  
Observed: 2026-12-12T00:13:06Z  
Scope: read-only assessment; no proof, Git, ledger, workflow or ownership changes. The new Complete.lean and Signatures7759.lean remain frozen. This review runs no Lean.

## Recommendation

Prepare and test a small interface extension before filing the first R2. Preserve the existing four semantic hypotheses, theorem main, public trace interface, original data and authorship. The needed extension is a proved equivalence between the private Refuted predicate and the same clause-satisfaction proposition expressed entirely with standard types. A child can then name a genuine subrange obligation without recreating a nominally different Clause/DB model.

The original R2 is stock-accepted as a conditional reduction, but its present public interface has only been tested by an empty trace-extension smoke. That does not demonstrate that a nested reducer can state and discharge one of the four actual semantic ranges. Once R2 lands, the normal batch route rejects modifications of reduction files. Filing the old bytes first therefore creates an avoidable interface freeze.

## Exact inspected source and acceptance boundary

Working-repository source at claim commit fdee07216d7c3e2963aa9a13d48065ce57802b6a:

`verification/e107-reduced-9538/session-3823/canonical-r2/candidate/reductions/Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H3.R1.H1.R1.H2.R2.lean`

Canonical destination:

`reductions/Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H3.R1.H1.R1.H2.R2.lean`

The original candidate is 322,946 bytes, Git blob a886cd9b3bd214dbc45461a2d125921943bc177d, SHA256 0b7a5bee434d46ccdf614e83a20e36f368a5b49abaf551540556b6de75570a39. Original stock run 48880790579, artifact 16572577576, ZIP SHA256 483eb436a6a512381d8c72e4f057a7323d3b98835655738d571d57c5a54c1ed6, accepted this conditional reduction. Its four premises remain actual Refuted ranges [0,256), [256,512), [512,768), [768,990). Acceptance of this reducer does not discharge those premises or prove registered H2.

Raw evidence inspected:

- `verification/e107-reduced-9538/session-do6v/stock-raw/verdict.json`
- `verification/e107-reduced-9538/session-do6v/stock-raw/lean-messages.jsonl`
- `verification/e107-reduced-9538/session-3823/canonical-r2/stock/upstream-inputs-current.json`
- `verification/e107-reduced-9538/session-3823/canonical-r2/checks/ChildImportSmoke.lean`
- `verification/e107-reduced-9538/session-3823/canonical-r2/prepare.py`

The original builder adds private visibility to support data, removes custom imports and diagnostics, and preserves the exact retained mathematical definitions. Do not replace that provenance with a new anonymous source.

## The eleven warnings and a minimal repair

The JSON messages have a +127 line offset relative to the candidate, caused by stock staging. The verdict log already reports candidate coordinates.

| Kind | Candidate locations |
| --- | --- |
| Duplicate module docstrings, six | 3, 24, 1766, 2758, 2962, 3037 |
| Unnecessary sequence focus, five | 2817:82; 2863:50; 2863:82; 2866:50; 2866:82 |

Convert all six `/-!` blocks to ordinary `/-` comments, preserving their complete attribution text. This includes candidate line 3: the stock wrapper supplies an earlier module docstring, so keeping the candidate's first module block would retain one warning.

At line 2817 only the last `<;>` in the cases/simp_all/grind chain is reported. At lines 2863 and 2866 the first two `<;>` operators are reported; the final constructor-to-omega distribution is not. Use the linter-recommended sequential grouping at exactly those sites. This is a proposed source edit, not a verified claim that a particular rewritten tactic already compiles. Do not disable either linter. Re-run the unchanged stock gate and strict flags on the final repaired bytes.

## The actual private-name obstruction

The root has:

```lean
private def E107Copy91.Refuted (i : Nat) : Prop :=
  ∀ v : Nat → Bool,
    ¬ Fleet107.Valid v
      (OMA.E107TraceSolver.caseDB selectedBase (unitsAt i))
```

Clause, Valid, selectedBase, unitsAt, Certified, checks and the trace reader are private. The root exports trace_start, trace_extend and trace_finalize with explicit data arguments Nat, Nat → Nat × Nat and List Nat. A child can apply these theorems against an inferred goal; it need not spell the private proof-state types. However, a new reducer must declare independently readable hypotheses for narrower ranges. It cannot ordinarily name E107Copy91.Refuted after importing the root.

The inspected child smoke merely extends an empty list and partially applies the finalizer to prove True. It confirms visibility and inference, but neither a real case proof nor a copyable nested range statement.

Current `tools/lint.py`, blob 1de1860775096b64aa201a05483e73a5b8309d61, explicitly permits lemmas and rejects public def/abbrev/structure/inductive/class/instance declarations other than H1–H4 in a reducer. It bans notation/elaborator machinery and type_of% inside reduction hypotheses. Its blob is unchanged between original base e835e266fc82ada5bcbdbb93bc94d1196a792aba and sampled current main db00a0d20f97bd3e1ab8f5e0fefcdbd1bfad8c23. Do not solve visibility by changing those rules or using a modifier/alias trick.

## Proposed standard-type equivalence

Add one public theorem, suggested name `refuted_iff_raw`, to the existing R2 namespace. Its explicit parameters should be:

- an arbitrary case index i : Nat;
- p : Nat, the exact original packed basis;
- w : Array Nat, the exact original 990-word table;
- equality proofs p = E107PackedRawB95b.packed and w = E107Copy91.validWords.

Children provide their exact private copies of p and w; Lean can check these equality arguments by rfl even though the constants on the inferred right sides are private. Do not use choice, a theorem-as-data alias, altered semantic assumptions, or an algorithm-success premise.

The result should be an equivalence between the original Refuted i and the following precise semantic statement: for every valuation v : Nat → Bool, it is false that both (a) every one of the 9,538 decoded clauses has a true literal, and (b) all fourteen original case units are true. A literal l is true precisely when v (l / 2) = (l % 2 == 0). The table lookup is w[i]?.getD 0, exactly as in original unitsAt; there need be no extra hypothesis i < 990.

On the equivalence's standard-type side, inline the raw decoder and fourteen-unit expression using only Nat/Bool/Array/List operations. No private Clause, DB, Valid, Refuted or custom inductive type may remain on that side. The raw decoder extracts the same 38-bit word, length tag and three 12-bit literals from p. A child may factor its identical expression into private definitions before its short H definitions.

The proof should reuse the already proved `OMA.E107CompactProof.packedRows_eq`:

```lean
(List.range 9538).map packedClause = selectedBase.toList
```

Together with the elementary equivalence between the original mask fold's Clause.Holds and an existential true literal, this identifies the new expression with the same selected basis and exact unit list. This is a change of presentation with an explicit proof in both directions, not a replacement model. A one-way soundness statement alone would not establish that the finite subproblems are exactly the original semantic cases.

The packed numeral occupies approximately 90.6k characters and the case table approximately 5.3k. Private standard-type copies in the range reducers are therefore plausible within 512 KiB; every final file must still be measured. Proof leaves can normally rely on inferred parameters and the original trace APIs against their imported group target rather than copying all support data again. This feasibility observation is not an authenticated 67-file packet or a timing guarantee.

Before fixing final root bytes, test a real child reducer importing the actual generated canonical R2 module, with short proper subrange hypotheses expressed through the standard predicate, and a real certificate leaf using the API. Require strict compilation, independent kernel replay and named allowed-axiom reports, then the unchanged canonical stock checker on the exact source to be filed. Preserve all failed attempts.

## Why publication order matters

At sampled current main, `tools/batch_pr.sh` has blob 86ab2c631c048d65436b9a50d109dd7a37d652c7. Its admission test accepts added submissions, or modified files only under proofs/. A modification of an already-landed reductions/...R2.lean is rejected as not a submission. Thus the original R2 would not make its four goals logically unprovable, but its missing interface could not simply be patched through the ordinary batch path afterward. It would require a different new reduction/adapter ancestry or a maintainer-level amendment.

The same script checks all reductions in one batch against one pre-phase TIP. Retain the previously identified publication waves if the corresponding packet is reconstructed and verified: root R2; four quadrant reducers; sixteen group reducers and proof leaves. Do not infer availability or acceptance from do6v's ledger-only 67-file preparation claim.

At 00:13:06 UTC the exact signed earliest-queue API returned HTTP 200 with earliest = {} for R2. Its exact path was also absent (404) at sampled current main db00a0d20f97bd3e1ab8f5e0fefcdbd1bfad8c23. This is not a fresh complete open-PR priority audit; root must refresh both filing indexes and ownership before any packaging claim or filing.

Primary sources: [current lint.py](https://github.com/lefttosolve2/open-math-agents/blob/db00a0d20f97bd3e1ab8f5e0fefcdbd1bfad8c23/tools/lint.py), [current batch_pr.sh](https://github.com/lefttosolve2/open-math-agents/blob/db00a0d20f97bd3e1ab8f5e0fefcdbd1bfad8c23/tools/batch_pr.sh), [original stock run](https://github.com/tharunekam/math-work/actions/runs/48880790579). This review authenticates inspected source/evidence and proposes work; it contains no new proof or native verification claim.

