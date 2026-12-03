# Publish the checked base-six orbit proof

The prepared commit is `aa3a56f2db541ecdc37386e4672992f45fdd1de0`. Its only change adds `proofs/oeis-a113917.R1.H2.R1.H1.lean` to upstream base `ac076b127c02829afe6a2a68c83e51a0d71b34bf`. The unmodified checker accepted the 395,105-byte proof at SHA-256 `44759b08468ac94ac87dba2484e7fd0ddbff66b2cb50ec10e39909def28e0734`. All fourteen checker, catalog and prerequisite inputs at the base match the acceptance receipt. The packet records a local candidate. Record a fork publication, upstream PR or merge only when its remote readback succeeds. [Binding](candidate-head-binding.json) · [Input comparison](../inputs-ac076.json) · [Isolated bundle restore](standalone-restore.json)

## Restore the exact commit

Run the following in Bash from the packet directory. Set `repo` to a local Open Math Agents checkout. The commands leave the active branch and checkout index in place.

```bash
set -euo pipefail
packet=$(pwd -P)
repo=/absolute/path/to/open-math-agents
up=https://github.com/lefttosolve2/open-math-agents.git
fork=https://github.com/tharunekam/open-math-agents.git
id=oeis-a113917.R1.H2.R1.H1
file="proofs/$id.lean"
base=ac076b127c02829afe6a2a68c83e51a0d71b34bf
head=aa3a56f2db541ecdc37386e4672992f45fdd1de0
branch=math-fleet/proof/4d3a2ae2ff40b7ee2006c435e80af738ba647b7f22e53f46f85f2cc3f55c6ddd
ref="refs/heads/$branch"
bundle="$packet/$id-ac076.bundle"
file_hash=44759b08468ac94ac87dba2484e7fd0ddbff66b2cb50ec10e39909def28e0734
printf '%s  %s\n' 752e0a806c8efb149b966657729beed4f9885ae349c1851fb6d6d0ea443fa7de "$bundle" | sha256sum -c -
git -C "$repo" cat-file -e "$base^{commit}" 2>/dev/null ||
  git -C "$repo" fetch --no-tags --depth=1 --filter=blob:none "$up" "$base"
git -C "$repo" bundle verify "$bundle"
git -C "$repo" bundle unbundle "$bundle"
test "$(git -C "$repo" rev-parse "$head^")" = "$base"
test "$(git -C "$repo" rev-parse "$head^{tree}")" = 7548e8185574b4082ac2ccf2dcc5ca86f8d83c07
test "$(git -C "$repo" diff-tree --no-commit-id --no-renames -r --name-status "$base" "$head")" = "$(printf 'A\t%s' "$file")"
test "$(git -C "$repo" rev-parse "$head:$file")" = 0116c550c4068d62836204f98bd5730a64151ea8
test "$(git -C "$repo" cat-file blob "$head:$file" | sha256sum | cut -d' ' -f1)" = "$file_hash"
```

## Check the publication fence

Read current upstream main, both reduction ancestors, exact proof path, target registry and all-state PR results for the target family. Inspect the changed files on matching PRs, including broader batch and reduction titles. Reuse an existing exact submission if one exists. Refresh all fourteen input object IDs from `../inputs-ac076.json` if main has advanced. Recheck the official candidate if proof bytes, checker inputs or prerequisite inputs change. Confirm the current worker and target generations in fleet control and acquire the publication lane for this exact head before publishing. The recorded external claim is a public comment on the reduction PR. The desk issued no lease. [Public claim](https://github.com/lefttosolve2/open-math-agents/pull/173525#issuecomment-7381476801)

## Push and verify

These commands assume an authenticated Git transport for `tharunekam/open-math-agents` and successful completion of the publication fence. A differing existing branch requires reconciliation. If a network request times out, read the exact branch and upstream PR first, then resume only the missing operation.

```bash
remote_head=$(git ls-remote --refs "$fork" "$ref" | cut -f1)
if [[ -z "$remote_head" ]]; then
  git -C "$repo" push "$fork" "$head:$ref"
else
  test "$remote_head" = "$head"
fi
test "$(git ls-remote --refs "$fork" "$ref" | cut -f1)" = "$head"
gh api --method GET repos/lefttosolve2/open-math-agents/pulls \
  -f state=all -f head="tharunekam:$branch" \
  --jq '.[] | {number, html_url, state, head: .head.sha, merged_at}'
```

After a final exact-file collision check, create one PR only if no matching one exists. Use the prepared body bound to the verified head. Save the actual URL and head after creation. A merge record requires both the upstream merged state and its merge timestamp.

```bash
gh pr create --repo lefttosolve2/open-math-agents --base main \
  --head "tharunekam:$branch" --title "$(cat "$packet/../PR_TITLE.txt")" \
  --body-file "$packet/PR_BODY-bound.md"
```

## Git data API payloads

The four `api-*.json` files carry ordinary GitHub Git database request bodies for the fork. The expected blob is `0116c550c4068d62836204f98bd5730a64151ea8`, the expected tree is `7548e8185574b4082ac2ccf2dcc5ca86f8d83c07`, and the prepared commit is `aa3a56f2db541ecdc37386e4672992f45fdd1de0`. Read existing objects before any retry. Verify the returned tree and complete commit metadata against the receipt. If the service returns a different commit ID, bind the actual head to the same base, tree and proof and refresh the coordinator and PR body before creating the ref. Read back the exact branch and PR after each write. The blob payload contains the full accepted proof and can be regenerated with standard base64 encoding.
