# Erdős H3 commit transport and verification

Prepared 2026-12-03 for W04. The only official attempt recorded here ended in a prerequisite-build fault at its 1,200-second limit. The candidate compiler did not start. Neither the branch nor an upstream PR was published by this audit.

## What the checker attests

The stock checker reads the submitted Lean file and canonical prerequisite sources, verifies the formal-conjectures checkout against the catalog pin, enforces the registered theorem type, compiles it, and audits the resulting theorem's axioms. It does not sign an OMA repository commit hash. The run wrapper separately checks the actual detached Git HEAD, root tree, parents, index, exact worktree paths, bytes and modes before and after stock execution. The verifier compares these records with the frozen manifest. The fleet coordinator binds an accepted artifact and its intent to the literal head SHA, proof SHA-256 and path. A different commit requires its own clean checked execution even if every proof byte matches.

Implementation references: `checkout/tools/check.sh` lines 44–52, 96–101, 120–142, 175–189 and 271–296; `run_bound.py` lines 39–81 and 175–186; `../w04-browser-reconcile/coordination.py` lines 263–317. Fleet staging policy: `../w04-browser-reconcile/OPERATING_PROTOCOL.md`, step 8.

## Exact b839 transport

The existing packet self-test reconstructs the single added proof blob `842159e2f3c82cd74ea028bdf4c43f8f0d5d7acf`, proof tree `15571f3d74abecbeead20e819fb8cc44e430bac8`, root tree `9879d24a131ea90c20462e3663897afcd31b7d2d`, and raw commit `b83912ab83aefeb9ba89d40977a37cfcef6e4d66` atop `b580ac3369b1bdf1d8c0606ac8365817d646aa72`. The raw headers retain the historical author, separate committer, and their two timestamps/time zone offsets. An empty anonymous Git client fetched the owner fork by this exact candidate SHA. Its upload-pack returned “not our ref”. The fork's current permission metadata, as observed by the publishing owner, independently reports push access.

An existing owner-authorized GitHub Codespace for the fork, if available in the requested local Brave session, can use its ordinary integrated Git terminal and its built-in repository authentication. Bring the packet into the Codespace and run the packet's local restore helper against a clone with the canonical parent, root tree and parent proof tree. After authorized staging, Git push of the already-restored commit to a new owner-approved fork ref preserves its SHA. Use create-only ref semantics with an expected absent destination. Read the ref, proof path, blob, and candidate SHA back from the fork before opening any PR. A different existing authorized authenticated Git clone can perform the same transport when its use fits the owner's instructions. This audit did not establish that such a Codespace or clone is available. A new Codespace may incur usage and is a separate decision.

GitHub documents terminal operations and the Codespace's built-in repository-scoped authentication at https://docs.github.com/en/codespaces/developing-in-a-codespace/using-source-control-in-your-codespace .

## Fresh connector-created candidate

The connector's create-blob/tree methods can fix the proof blob and resulting tree precisely. Its create-commit method exposes the message, root tree, and parents. It does not expose the original raw commit or the two identity/date headers. A newly created commit is a distinct candidate C′ unless the actual remote SHA independently equals b839. A GitHub web editor can likewise produce a distinct commit.

If the publishing owner elects to prepare a new candidate, first satisfy the source/staging gates applicable at that moment. The operating protocol specifies a clean fork branch from current upstream main. Read its parent and canonical prerequisites, overlay only the exact historical proof blob, and retain parker-spec PR #108944 credit in the commit message and the PR. Obtain the actual unreferenced commit SHA from the normal GitHub connector and read it back from the fork. Check its raw parents, resulting tree, single added proof path and blob. If direct fetch cannot serve the dangling object, authorized staging may attach it to a dedicated new fork ref first. Verify the read-back head using a separate read. This is preparation, not upstream submission.

Materialize that exact SHA in an isolated detached checkout and freeze a new manifest from its raw headers and all actual inputs. Run the unchanged stock checker there, preserve its terminal result and only then bind a new successful result and publication intent to C′. A required rebase produces another new SHA and repeats this check. Fresh ownership, canonical prerequisites and collision lookups still apply at publication time. The public desk returned no lease; preserve `Lease: none` and the original historical author credit when submitting.

This route uses no browser credentials outside their normal authentication surface. It supplies no proxy outcome or inferred acceptance for b839 or C′.
