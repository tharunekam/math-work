# Group0 gate activation handoff

The three gate files are frozen and ready for the owning parent to integrate.
This preparation has not activated a workflow or established stock/native Lean
acceptance.

## Frozen identities

- Research sources: `ae6d33ac2615c421cf86405e6ba7f2945247c779`.
- Latest observed canonical upstream: `b91f71606d8d9939e7af985a31ccbe36a5a54818`.
- Group0 ownership claim: `2f16ff57179cc4f3942875baa7c34ff22c31b334`.
- Peer Root claim: `1325e4fc33c20f01bfadf284f5ed6b719915321f`, owned by
  `sess-20261214-0409-8f15`.
- Peer Root: `lemmas/E107Session8f15/Root.lean`, 322,143 bytes,
  SHA256 `e1ad997a5e1c281e0af7dec198350da35de60b5804e46e5f74320f94f5e0a1f2`.

| Prepared file | Destination in the E107 worktree | SHA256 |
| --- | --- | --- |
| `check.py` | `verification/e107-reduced-9538/session-df99/group0/gate/check.py` | `96b36bd55fd15e7e69f80b8d179c83a7362345a6c5fe49186549ddb7081c2f99` |
| `request.json` | `verification/e107-reduced-9538/session-df99/group0/gate/request.json` | `80dffce6dd3b3cc6dabf0a21cc3f8b0b2711c4d8f82524c059ac3f32a2d768d2` |
| `e107-packet-group0-df99.yml` | `.github/workflows/e107-packet-group0-df99.yml` | `5d36b0fbe4eec62bda95c49e8908e2fccd3306abbabb501f10df6c2fa3c33c81` |

## Integration

1. Finish the independent final-gate review. Preserve the peer Root bytes and all
   other sessions' sources and claims.
2. Integrate the three files at the exact destinations above. Retain
   `root-binding-review.json`, `current-upstream-refresh.json`, and the actual
   independent preflight evidence alongside the session's verification record.
   `PREPARATION_SHA256SUMS` records the complete local preparation inventory.
3. Commit with session `sess-20261214-0410-df99`, pull with rebase, and push without
   force to the existing E107 problem branch. The prepared workflow has a push
   trigger for this branch and these exact gate/source paths. No dispatch step is
   required.
4. Bind the hosted run and retained artifact to the actual resulting Git commit.
   Recheck all frozen source identities if concurrent commits change a required
   source. The driver also rejects any source hash mismatch in its actual
   checkout.

## Evidence and acceptance

The peer Root passed 323 independent source/preflight checks. All six actual
unmodified-current-linter invocations returned zero, exact expected contract
fields, and empty stderr. The latest upstream has the identical tools tree,
all 103 trusted tool/data files, and all six canonical ancestors as that linted
snapshot; `current-upstream-refresh.json` binds the existing receipts to the
refreshed gate without duplicate execution.

The actual gate still requires all six genuine stock stages, all 14 strict
compiler plus fresh kernel pairs, all 16 literal type examples, all 28
standard-only axiom reports, and all 34 recorded commands. Root is the first
actual stock stage; downstream execution requires its acceptance. The original
checker, limits, guards, nonce requirements, allowed axioms, runtime, and canonical
seed policy remain unchanged.

Only the successful complete gate can establish `group0_closed=true`, covering
exactly cases `[0,163)` and its original quadrant H1. It does not prove the full
quadrant, all 990 cases, registered H2, or the registered E107 theorem. Preserve
the complete failure artifact if any required stage fails, times out, or remains
incomplete; static review alone does not satisfy this acceptance gate.
