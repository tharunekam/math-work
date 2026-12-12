# Deterministic full source transport

This package reconstructs a local Git source commit from the already durable full
source archive. It preserves the existing strict compiler, fresh kernel checker,
literal-contract, and named-axiom driver. It does not itself establish any Lean
theorem or claim that its derived commit is a remote branch head.

The frozen source base is `8760d5b203650dc2c82b91daa45cc6aacd47cc30`.
The independently reconstructed source tree is
`8b502ce5223ee1b289d637bf495dc88589c251d4`. The explicit bytes in
`commit-payload.txt` identify local derived commit
`7098ae7a2503e3ad94f5013b83c111c1f370e481`.

The deterministic automation identity in that payload uses the frozen base
commit's timestamp. It describes source transport only and does not replace or
change credits in any source file. Every archived source byte remains unchanged.

`request.json` binds the base tree, compressed archive, compressed and decoded
manifests, full commit payload, and expected derived identities. The archive
contains exactly 1,694 leaf modules, 55 branch-group modules, and one root module
(18,967,957 source bytes). It may add only those exact generated paths. Existing
Cell0028 and Cell0029 must retain their exact mode and bytes; all other base
entries remain unchanged.

`materialize.py` defaults to read-only verification. It rejects missing, extra,
duplicate, linked, noncanonical, changed-mode, or hash-mismatched members and
checks the independent expected tree before any write. In explicit `--write`
mode, its script, request, and commit payload must themselves match the immutable
control checkout. It then writes only verified content-addressed Git objects;
it never changes a ref, index, or working source file. Its report must be outside
the checkout, and it verifies unchanged HEAD, refs, index, and tracked worktree.

The later verification workflow fetches the real remote base, materializes and
records this exact local commit, and uses the unchanged runner's `git show`
source reads. Requests and receipts must state this derivation explicitly rather
than claiming that the generated commit was fetched from GitHub. All actual
source compilation, fresh kernel replay, exact contracts, and axiom gates remain
mandatory. Full-tree completion and the separate upstream stock-format decision
remain outside this transport check.

`test_materialize.py` exercises malformed archives, path/mode restrictions,
preserved base entries, and rejected substitutions without any Git writes or
Lean execution. The full read-only receipt additionally binds all 1,750 real
source members and the independently derived tree.
