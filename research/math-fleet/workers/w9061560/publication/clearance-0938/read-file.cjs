"use strict";

async function readScopeFile(row,get) {
  const cmp=async function readImmutableComparison(row, get) {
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
};
  const current=async function readPinnedPullFiles(row, get) {
  const prefix = "https://api.github.com/repos/lefttosolve2/open-math-agents/pulls/" + row.number;
  const before = await get(prefix);
  const record = {
    number: row.number,
    expected_head: row.headSha,
    roster_base: row.baseSha,
    before: {head: before.head.sha, base: before.base.sha, changed_files: before.changed_files,
      updated_at: before.updated_at, title: before.title, state: before.state, merged: before.merged},
    source_files_read: false
  };
  if (before.head.sha !== row.headSha) {
    return {...record, status: "HEAD_CHANGED_REQUIRES_ORIGINAL_TREE"};
  }
  if (!Number.isSafeInteger(before.changed_files) || before.changed_files > 3000) {
    return {...record, status: "API_FILE_LIMIT_REQUIRES_ORIGINAL_TREE"};
  }
  const files = [];
  const pageCount = Math.max(1, Math.ceil(before.changed_files / 100));
  for (let page = 1; page <= pageCount; page++) {
    const result = await get(prefix + "/files?per_page=100&page=" + page);
    if (!Array.isArray(result)) throw new Error("Changed-file response is not an array");
    for (const file of result) {
      files.push({
        filename: file.filename,
        previous_filename: file.previous_filename || null,
        status: file.status,
        sha: file.sha,
        additions: file.additions,
        deletions: file.deletions,
        changes: file.changes
      });
    }
  }
  const after = await get(prefix);
  record.after = {
    head: after.head.sha, base: after.base.sha, changed_files: after.changed_files,
    updated_at: after.updated_at, state: after.state, merged: after.merged
  };
  record.files = files;
  const stable = before.head.sha === after.head.sha &&
    before.base.sha === after.base.sha && before.changed_files === after.changed_files;
  const complete = files.length === before.changed_files &&
    new Set(files.map(file => file.filename)).size === files.length;
  record.source_files_read = stable && complete;
  record.status = stable && complete ? "PINNED_CHANGED_FILES_COMPLETE" : "REQUIRES_RECONCILIATION";
  return record;
};
  let compare=null, compareError=null;
  try {compare=await cmp(row,get);}catch(error){if(error.rateLimited)throw error;compareError=String(error);}
  if(compare?.source_files_read)return compare;
  const record=await current(row,get);
  if(record.source_files_read && (record.before.base!==row.baseSha || record.after.base!==row.baseSha)) {
    record.source_files_read=false; record.status="BASE_CHANGED_REQUIRES_ORIGINAL_TREE";
  }
  if(record.source_files_read && !record.files.every(f=>/^[0-9a-f]{40}$/.test(f.sha))) {
    record.source_files_read=false;record.status="UNBOUND_CHANGED_FILE_SHA";
  }
  if(compareError)record.comparison_error=compareError.slice(0,300);
  if(compare&&!compare.source_files_read)record.comparison_status=compare.status;
  return record;
}

module.exports=readScopeFile;
