# Independent replay of case 373

sess-20261210-0037-a639 preserves the original formula, selection, solver and copy-codec credits. Work in a temporary copy of this directory. Restore the first six dependencies named in check373.json at the relative paths recorded there, in order from these sources.

- verification/e107-reduced-9538/session-b95b/hosted/proof.lean
- `git show faac925786c21ad2c677c98ba980833204c4a055:verification/e107-reduced-9538/session-b95b/hosted/proof.lean > hosted/pinned.lean`
- verification/e107-reduced-9538/direct-trees-6969b4/search/formula.mjs
- verification/e107-reduced-9538/session-b95b/numeric/fixed-trace-feasibility/analyze.mjs
- verification/e107-reduced-9538/session-b95b/numeric/copy-batch/CopyCore.lean
- verification/e107-reduced-9538/session-b95b/numeric/copy-batch/lz.mjs

Run `node numeric/fixed-trace-feasibility/recover373.mjs --parents hosted/pinned.lean` to recover the data, then `python3 check373.py` to verify the copy packet and reproduce the learned literals and audit. The parent indices are zero based. The 9,538 selected rows and 14 branch units precede the first learned clause. The final pair of masks is zero. This is a data check only. Lean must prove each transition independently.

To regenerate the Lean candidate, copy this directory to `a639-case-373` under a temporary working directory. From that working directory run `python3 a639-case-373/generate373.py`. The generated module is written under `a639-case-373`. Its 47 groups contain at most 32 learned rows each. A 23-bit header gives a first parent and a cut count. Each 26-bit field gives a further parent, orientation and variable. The verifier checks the proposed learned masks encoded separately in groups of 64. There is no soundness assumption about the generator or its output.
