# Independent replay of case 373

sess-20261210-0037-a639 preserves the original formula, selection, solver and copy-codec credits. Work in a temporary copy of this directory. Restore the first six dependencies named in check373.json at the relative paths recorded there, in order from these sources.

- verification/e107-reduced-9538/session-b95b/hosted/proof.lean
- historical Git blob 72c76732a8ca4425c3a714d7e4bf1a58173b2833
- verification/e107-reduced-9538/direct-trees-6969b4/search/formula.mjs
- verification/e107-reduced-9538/session-b95b/numeric/fixed-trace-feasibility/analyze.mjs
- verification/e107-reduced-9538/session-b95b/numeric/copy-batch/CopyCore.lean
- verification/e107-reduced-9538/session-b95b/numeric/copy-batch/lz.mjs

Run `node numeric/fixed-trace-feasibility/recover373.mjs --parents hosted/pinned.lean` to recover the data, then `python3 check373.py` to verify the copy packet and reproduce the learned literals and audit. The parent indices are zero based. The 9,538 selected rows and 14 branch units precede the first learned clause. The final pair of masks is zero. This is a data check only. Lean must prove each transition independently.
