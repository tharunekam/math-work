# E107 read-only full artifact authentication, session 026b

This is an **unactivated** authentication packet for the already completed native run
49248379289, attempt 1, job 151511960620, workflow 453208432, at commit
`6e3d55980085991e7a32fd478e690f8e9ffee5ed` in `tharunekam/math-work`.

The native run and its compact transcript have passed their separate checks.
This packet has **not** authenticated the complete full ZIP yet. The final source
inventory maps the approved enabled variant to `request.json`, while retaining
the reviewed disabled variant as `request.disabled.json`. No active authentication
workflow has been installed. The parent must freeze that source packet and then
activate the separately pinned workflow. No Lean process is launched here. No
archived Python, Lean, shell, workflow, or binary is executed.

## Exact inputs

| Input | Identity |
| --- | --- |
| Compact artifact | ID 16733550793; 7,672,944 bytes; SHA256 `135cc67b3073aa763adb04daf184a4074bc059e74710b6ce4d5e3dc539420781` |
| Full artifact | ID 16732672604; 559,709,559 bytes; SHA256 `6883ad2d0b7a3cc61f8dfd761fd98829ddcce4e833e601578514c2fb78b43b0d` |
| Reviewed reader | 44,550 bytes; SHA256 `807d477d2f6554d0bdc3da3a963873e570b26dc29ff64533a9a03f53fd97adfc`; Git blob `310dde1b682f862f21e9fa5f519db8713a6ac1ab` |
| Official serializer text | 29,583 bytes; SHA256 `a78bb4583a9746dea78570c1885500356da9bd1ecebdcb199645cf42709d890d`; Git blob `be31567876a7965f01e6ff17f19709298b70caa8` |
| Six original source files | Commit `02debd1b82682de8c110cbc7f93986bebf99f1ac`; reader checks their exact original source descriptors |

The reader remains byte-identical to the separately reviewed v2 source. Its
acceptance boundary is a complete source-bound hosted transcript and all outer
and nested artifact payloads, with pinned standard Lean/Mathlib runtime trusted
as specified by the original gate. It does not claim upstream stock acceptance.

## What the future hosted job does

1. Checks out the authentication packet at an immutable commit, the exact native
   control commit, and the exact source commit. All three sparse checkouts use
   the pinned checkout action and disable credential persistence.
2. Checks driver, reader, serializer, and request hashes before executing the
   driver. The request also binds the inert workflow template. The driver checks
   its actual executing workflow bytes against that template with only the two
   explicitly allowed placeholders resolved.
3. Gets raw run, attempt, jobs, artifacts, and executing-workflow metadata with
   read-only `gh api` calls. The original native run and sole job must be terminal
   successes. Incomplete inventories, stale attempts, other heads, duplicate
   artifact names, wrong IDs, expiry, wrong sizes, or wrong API digests fail.
4. Gets each artifact ticket with a nonredirecting authenticated request to the
   exact `api.github.com` artifact endpoint. It downloads the signed HTTPS target
   using a fresh request without credentials, checks exact length and full
   SHA256, and never retains the signed URL or API token.
5. Runs only the reviewed reader with `--require-pass --full-zip` and the exact
   serializer source. The reader uses only read-only `git show` subprocesses.
   A Git object-directory alternate makes the six original source blobs
   available without explicit fetching or updating any ref. Lazy fetching is
   disabled for those reads.
6. Requires exit code zero, the exact full-authentication status, both full
   payload flags, the exact reader identity, and the exact original run and
   archive identities. A compact-only report or authenticated failed prefix
   cannot pass. Source hashes are checked again after execution.
7. Uploads a small evidence artifact even if a prior step fails. It contains the
   complete reader report, execution report, actual commands, raw stdout and
   stderr, raw API metadata, the executed workflow, source files, context, and
   file inventory. The downloaded compact/full ZIPs are outside the upload
   tree; the original GitHub artifacts remain the durable binary evidence.

All workflow permissions are `contents: read` and `actions: read`. There is no
Lean command, Git commit, push, branch update, pull request, or mutation API.
The job has a 75-minute deadline. Metadata calls have 120-second deadlines,
downloads have 900-second deadlines with bounded chunks, and the reviewed
reader has a 1,800-second deadline. Timeout and other failures stay failures.

## Freeze and activation recipe for the parent

Destination of this packet:
`verification/e107-reduced-9538/session-026b/artifact-auth-v2/`.

The retained `request.disabled.json` has `enabled: false` and
`status: DISABLED_PENDING_IMMUTABLE_PACKET_FREEZE`. The prepared
`request.enabled.json` changes **only** those two values to `true` and
`READY_AFTER_NATIVE_SUCCESS`, respectively; the exact original native success
is already observable. Follow the final inventory: copy this enabled variant to
the source packet's `request.json` and preserve the disabled variant and review
receipts. The original local `request.json` remains the disabled review input.
Freeze the complete enabled source packet at commit **B** and record its
`request.json` SHA256 **R**. Neither B nor R is written into the request itself,
avoiding a self-referential Git-commit or file-hash requirement.

Create the future workflow at
`.github/workflows/e107-root-artifact-auth-026b.yml` by reading
`workflow.inert.yml` from B and replacing every `__AUTH_PACKET_COMMIT__` with B
and every `__AUTH_REQUEST_SHA256__` with R. Make no other change. Commit and push
that workflow as the separate activation commit. The workflow checks out B,
and the driver independently retrieves and matches the executing workflow
against the reviewed template. The request binds all executable inputs and the
template; the activated workflow binds the request and immutable packet commit.

Merely storing this inert template under the packet destination does not start
a workflow. This preparation made no remote mutation and ran no Lean process.

## Offline validation

From this workspace:

```bash
python3 e107-026b/host-auth-v2/review/test_host_auth.py
```

The 51-case report is `review/static-preflight.json`. It covers Python/YAML/Bash
syntax, disabled request behavior, the actual local terminal metadata, full
report schema, failed native metadata, compact-only rejection, HTTPS redirect
and credential isolation, truncated/extra/different payloads, and retention of
raw command streams after nonzero exit. Transport and full-report fixtures are
synthetic rejection tests. They do not establish full native-payload acceptance.
