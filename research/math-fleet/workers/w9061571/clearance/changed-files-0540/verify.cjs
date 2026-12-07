"use strict";

const fs = require("node:fs");
const path = require("node:path");
const crypto = require("node:crypto");
const assert = require("node:assert/strict");

function verify(records, roster) {
  function require(value,message) { if (!value) throw new Error(message); }
  const sha = /^[0-9a-f]{40}$/;
  const index = new Map(roster.rows.map(row => [row.number + "@" + row.headSha, row]));
  require(index.size === roster.rows.length && records.length === index.size, "Incomplete roster");
  const seen = new Set(), hits = [], counts = {}, methods = {};
  let entries = 0, names = 0;
  for (const record of records) {
    const key = record.number + "@" + record.expected_head;
    const row = index.get(key);
    require(row && !seen.has(key), "Duplicate or unregistered version " + key);
    seen.add(key);
    require(record.source_files_read === true && record.roster_base === row.baseSha, "Unbound version " + key);
    const files = record.files;
    require(Array.isArray(files) && new Set(files.map(file => file.filename)).size === files.length,
      "Duplicate or missing filenames " + key);
    require(files.every(file => typeof file.filename === "string" && file.filename.length > 0
      && sha.test(file.sha) && typeof file.status === "string"
      && (file.previous_filename === null || typeof file.previous_filename === "string")),
      "Invalid changed-file entry " + key);
    if (record.status === "PINNED_CHANGED_FILES_COMPLETE") {
      const before = record.before, after = record.after;
      require(before.head === row.headSha && after.head === row.headSha &&
        before.base === row.baseSha && after.base === row.baseSha &&
        before.changed_files === files.length && after.changed_files === files.length &&
        files.length <= 3000, "Unstable GitHub PR file list " + key);
    } else {
      require(record.status === "IMMUTABLE_COMPARISON_COMPLETE" &&
        record.source_read_method === "IMMUTABLE_BASE_HEAD_COMPARE", "Unknown read method " + key);
      const c = record.comparison;
      require(c.base === row.baseSha && c.final_commit === row.headSha &&
        c.returned_commits.at(-1) === row.headSha && sha.test(c.merge_base) &&
        ["ahead","diverged"].includes(c.status) && Number.isSafeInteger(c.ahead_by) &&
        c.total_commits === c.ahead_by && c.ahead_by > 0 && files.length < 300 &&
        record.url === "https://api.github.com/repos/lefttosolve2/open-math-agents/compare/" +
          row.baseSha + "..." + row.headSha, "Unbound or truncated immutable comparison " + key);
    }
    methods[record.status] = (methods[record.status] || 0) + 1;
    entries += files.length;
    for (const file of files) {
      for (const name of [file.filename, file.previous_filename].filter(Boolean)) {
        names++;
        const family = /oeis-a262982/i.test(name) ? "A262982" :
          /Green14\.W_3_15/i.test(name) ? "Green14.W_3_15" :
          /OeisA67599\.conjecture/i.test(name) ? "OeisA67599.conjecture" : null;
        if (family) {
          counts[family] = (counts[family] || 0) + 1;
          hits.push({family, number: row.number, head: row.headSha, name, status: file.status, sha: file.sha});
        }
      }
    }
  }
  require(seen.size === index.size, "Some versions remain unread");
  return {versions: seen.size, changed_file_entries: entries, names_including_rename_origins: names,
    methods, family_counts: counts, family_matches: hits};
}

function readBound(file, expectedGit) {
  const data = fs.readFileSync(file);
  const hash = crypto.createHash("sha1");
  hash.update("blob " + data.length + "\0");
  hash.update(data);
  assert.equal(hash.digest("hex"), expectedGit, "Git object mismatch at " + file);
  return JSON.parse(data);
}

if (require.main === module) {
  const dir = process.argv[2] || __dirname;
  const manifest = JSON.parse(fs.readFileSync(path.join(dir, "manifest.json")));
  const roster = readBound(path.join(dir, manifest.roster.path), manifest.roster.git);
  const records = [];
  for (const shard of manifest.shards) {
    const part = readBound(path.join(dir, shard.name), shard.git);
    assert.equal(part.length, shard.rows);
    records.push(...part);
  }
  const result = verify(records, roster);
  assert.deepEqual(result, manifest.result);
  process.stdout.write(JSON.stringify(result, null, 2) + "\n");
}
module.exports = verify;
