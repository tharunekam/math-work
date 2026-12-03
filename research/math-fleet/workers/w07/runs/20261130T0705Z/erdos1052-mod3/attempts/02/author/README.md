# Exact source package, revision 2

The canonical candidate and its proofs/ copy both have SHA256 07100abc275e388dbfdbc3a17aafdb67f7457f58efea046fde6c377abc30e7c7. The registered reduction is copied under reductions/ for the unchanged repository linter. No symlink arrangement is required.

Run `python3 check_source.py --repo /path/to/open-math-agents` with the recorded checker bytes. This only repeats static source and lint checks. It does not establish actual Lean compilation or acceptance.

The first source failed run46373841169 because six sequential rewrite/normalization blocks could leave a normalization command with no remaining goal; the actual run reported three errors. Revision2 only uses `<;> norm_num` after those rewrites. The target, argument, imports, official checker and hosted adapter are unchanged. The first source and failure metadata are preserved under revisions/failed-e29e2a62 and in the separate immutable attempt01 artifact.

Actual revision2 verification is tracked separately at source3b798dad20ecf7fab0187cbfcd9feeae0dd00b82, run46375577469. It was queued at the last recorded observation; no compiler acceptance is claimed by this package.
