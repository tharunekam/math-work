async function readPinnedPullFiles(row, get) {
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
}

if (typeof module !== "undefined") {
  module.exports = {readPinnedPullFiles};
  if (require.main === module) {
    const fs = require("node:fs");
    const roster = JSON.parse(fs.readFileSync(process.argv[2], "utf8"));
    const number = Number(process.argv[3]);
    const row = roster.rows.find(value => value.number === number);
    if (!row) throw new Error("Requested PR is absent from the captured roster");
    const get = async url => {
      const response = await fetch(url, {
        headers: {"Accept": "application/vnd.github+json", "User-Agent": "w9061571-source-replay"},
        signal: AbortSignal.timeout(30000)
      });
      if (!response.ok) throw new Error("GitHub HTTP " + response.status);
      return response.json();
    };
    readPinnedPullFiles(row, get).then(record => {
      console.log(JSON.stringify(record, null, 2));
    }).catch(error => {
      console.error(String(error));
      process.exitCode = 1;
    });
  }
}
