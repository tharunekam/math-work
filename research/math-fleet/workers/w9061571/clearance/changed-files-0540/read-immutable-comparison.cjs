"use strict";

async function readImmutableComparison(row, get) {
  const url = "https://api.github.com/repos/lefttosolve2/open-math-agents/compare/" +
    row.baseSha + "..." + row.headSha;
  const result = await get(url);
  const record = {
    number: row.number,
    expected_head: row.headSha,
    roster_base: row.baseSha,
    source_read_method: "IMMUTABLE_BASE_HEAD_COMPARE",
    url,
    comparison: {
      status: result.status,
      base: result.base_commit?.sha,
      merge_base: result.merge_base_commit?.sha,
      final_commit: result.commits?.at(-1)?.sha,
      total_commits: result.total_commits,
      ahead_by: result.ahead_by,
      behind_by: result.behind_by,
      returned_commits: result.commits?.map(commit => commit.sha)
    },
    source_files_read: false
  };
  const files = result.files;
  const bound = result.base_commit?.sha === row.baseSha &&
    result.commits?.at(-1)?.sha === row.headSha &&
    (result.status === "ahead" || result.status === "diverged") &&
    Number.isSafeInteger(result.total_commits) && result.total_commits > 0 &&
    result.total_commits === result.ahead_by;
  const complete = Array.isArray(files) && files.length < 300 &&
    new Set(files.map(file => file.filename)).size === files.length &&
    files.every(file => /^[0-9a-f]{40}$/.test(file.sha));
  record.files = Array.isArray(files) ? files.map(file => ({
    filename: file.filename,
    previous_filename: file.previous_filename || null,
    status: file.status,
    sha: file.sha,
    additions: file.additions,
    deletions: file.deletions,
    changes: file.changes
  })) : [];
  record.source_files_read = bound && complete;
  record.status = bound && complete ? "IMMUTABLE_COMPARISON_COMPLETE" :
    "REQUIRES_FULL_PR_OR_TREE";
  return record;
}

module.exports = readImmutableComparison;
