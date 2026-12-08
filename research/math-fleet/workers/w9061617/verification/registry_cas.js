/* Commit one already-computed official agent_claims.py proposal.
 * Supply github(name, args) returning the connector CallToolResult. The function checks both heads,
 * the one-file diff, the stored output bytes and the final ownership record. Replan a stale proposal.
 */
(async function commitRegistryPlan({proposal, github, message}) {
  const repo = "tharunekam/math-work";
  const branch = "agent-operations";
  const path = "research/agent-operations/CONTROL.json";
  async function checked(name, args) {
    const result = await github(name, args);
    if (result.isError) throw Error(result.structuredContent?.error || name + " failed");
    return result.structuredContent;
  }
  async function head(ref) {
    return (await checked("fetch_commit", {repo_full_name: repo, commit_sha: ref})).commit.sha;
  }
  async function heads() {
    const [modern, legacy] = await Promise.all([
      head(branch), proposal.legacy_head ? head("math-fleet-control") : null
    ]);
    return {modern, legacy};
  }
  const matches = snapshot => snapshot.modern === proposal.expected_head &&
    (!proposal.legacy_head || snapshot.legacy === proposal.legacy_head);
  if (!proposal.changed) return {status: proposal.status, changed: false};
  if (!matches(await heads())) return {status: "stale_proposal", changed: false};
  const current = await checked("fetch_file", {
    repository_full_name: repo, ref: proposal.expected_head, path
  });
  if (current.sha !== proposal.expected_blob) throw Error("input registry blob differs");
  const newBlob = await checked("create_blob", {
    repository_full_name: repo, content: proposal.content, encoding: "utf-8"
  });
  if (newBlob.sha !== proposal.new_blob) throw Error("output registry blob differs");
  const tree = await checked("create_tree", {
    repository_full_name: repo,
    base_tree_sha: proposal.expected_head,
    tree_elements: [{path, mode: "100644", type: "blob", sha: newBlob.sha}]
  });
  const commit = await checked("create_commit", {
    repository_full_name: repo, parent_sha: proposal.expected_head, tree_sha: tree.sha, message
  });
  const [diff, before] = await Promise.all([
    checked("fetch_commit", {repo_full_name: repo, commit_sha: commit.sha}),
    heads()
  ]);
  const files = diff.commit.files || [];
  if (files.length !== 1 || files[0].filename !== path) throw Error("unexpected registry commit diff");
  if (!matches(before)) return {status: "stale_proposal", changed: false};
  let refError = null;
  try {
    const move = await github("update_ref", {
      repository_full_name: repo, branch_name: branch,
      expected_sha: proposal.expected_head, sha: commit.sha, force: false
    });
    if (move.isError) refError = move.structuredContent?.error || "GitHub rejected the ref move";
  } catch (error) {
    refError = String(error);
  }
  const after = await heads();
  if (after.modern !== commit.sha) {
    let ancestry;
    try {
      ancestry = await checked("compare_commits", {
        repo_full_name: repo, base: commit.sha, head: after.modern
      });
    } catch (error) {
      return {status: "inspect_before_retry", commit: commit.sha, head: after.modern, refError};
    }
    const status = ancestry.status || ancestry.compare?.status || ancestry.comparison?.status;
    if (!["ahead","identical"].includes(status))
      return {status: refError ? "stale_proposal" : "inspect_before_retry", commit: commit.sha,
        head: after.modern, refError};
  }
  const stored = await checked("fetch_file", {repository_full_name: repo, path, ref: after.modern});
  if (after.modern === commit.sha && stored.sha !== newBlob.sha)
    throw Error("new head has an unexpected registry blob");
  const record = JSON.parse(stored.content).tasks[proposal.task];
  const expected = JSON.parse(proposal.content).tasks[proposal.task];
  if (JSON.stringify(record) !== JSON.stringify(expected))
    return {status: "record_advanced", commit: commit.sha, head: after.modern, record};
  return {status: proposal.status, changed: true, commit: commit.sha, head: after.modern,
    blob: newBlob.sha, readback_blob: stored.sha, legacy_before: before.legacy,
    legacy_after: after.legacy, revision: proposal.revision, record};
})
