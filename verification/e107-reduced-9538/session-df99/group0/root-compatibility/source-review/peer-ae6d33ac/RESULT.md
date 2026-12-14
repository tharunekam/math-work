# Peer Root dependency review passed

Reviewer: `sess-20261214-0410-df99`. Root claim owner and author:
`sess-20261214-0409-8f15`.

**323 checks passed, zero failed.** The committed peer Root is exactly the
single-use leaf inlining under review and passes the unmodified current static
checker in all six Group0 stages. Canonical Lean and kernel acceptance remain
pending in the complete Group0 gate.

## Immutable source

- Commit: `ae6d33ac2615c421cf86405e6ba7f2945247c779`
- Path: `lemmas/E107Session8f15/Root.lean`
- Size: `322143` bytes
- SHA256: `e1ad997a5e1c281e0af7dec198350da35de60b5804e46e5f74320f94f5e0a1f2`
- Git blob: `6fb29295a576e9150d58b399930e0c6f0d6d208c`

## Structural result

The peer deleted 128 private `Segment.leaf` declarations, each with exactly one
use in its immediate `Segment.join` parent, and inserted each exact right-hand
side in parentheses at that use. The independent reviewer reconstructs the
original bytes exactly by reversing these changes. Every other byte remains
unchanged.

All 127 named joins and all 1926 literal atoms retain their values and order.
The complete table was independently parsed before and after compaction. The
actual local definition inventory falls from 410 to 282, under the unchanged
300-definition checker limit. All 566 retained declaration headers match the
original inventory, including the Root theorem and the four hypothesis types.
The hypothesis bodies and every linter theorem/import/target/module field also
match exactly. Nine pinned downstream Group0 sources contain no references to
any removed private name. The current lexer finds no `sorry`, `admit`, or
`axiom` token in compiled source.

The Root target remains the same conditional theorem with all four original
case-range hypotheses. This change adds no case refutations and does not close
the complete 990-case Root theorem.

## Actual static-checker runs

Unmodified `tools/lint.py` is pinned to upstream `9c31fa9240be259eb46ebd66c2505f6af880de44`,
SHA256 `645bbcc96e42ac63cff41ed7d66c285e5e08a56fed3b77a5731b5b5557f6f044`. All trusted catalog,
supplemental data, original canonical reduction, and downstream stage inputs
were authenticated before copying into the isolated workspace.

| Stage | Exit | Hypothesis count | Original contract fields |
| --- | ---: | ---: | --- |
| root | 0 | 4 | exact match |
| quadrant | 0 | 2 | exact match |
| intermediate | 0 | 3 | exact match |
| leaf00 | 0 | 0 | exact match |
| leaf01 | 0 | 0 | exact match |
| leaf02 | 0 | 0 | exact match |

Each run returned `ok: true`, `errors: []`, and empty stderr. The exact argument
vectors, working directory, elapsed times, raw stdout/stderr identities, and
complete JSON verdicts are preserved in `report.json` and the six pairs of raw
stage logs. The original failed-Root linter audit remains untouched.

## Reproduce and limitations

From the workspace root, run:

```sh
python3 audit/root-compaction-df99-review/review.py \
  --candidate-commit ae6d33ac2615c421cf86405e6ba7f2945247c779 \
  --output audit/root-compaction-df99-review/replayed-peer-ae6d33ac
```

This review performs no Lean compilation and no kernel replay. It does not
assert standard-only final axioms, a closed Group0 theorem, upstream acceptance,
or merge. Its machine-readable status is
`STATIC_TRANSFORMATION_AND_CURRENT_LINT_PASS_NATIVE_GATE_PENDING`.

The disposable `lint-workspace/` contains authenticated copied replay inputs.
It need not be committed alongside these receipt files; all immutable identities
and the exact replay script are preserved.
