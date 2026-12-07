"use strict";

function verifyPinnedChangedFiles(roster, records) {
  function check(condition, message) {
    if (!condition) throw new Error(message);
  }
  const expected = roster.rows.filter(row =>
    /\[batch\]|262982|Green14|W_3_15|erdos.?107/i.test(row.title));
  const expectedMap = new Map(expected.map(row => [row.number, row]));
  check(records.length === expectedMap.size, "complete priority selection");
  check(new Set(records.map(row => row.number)).size === records.length, "unique pull numbers");
  const matches = [];
  let filenames = 0;
  let changedBases = 0;
  for (const record of records) {
    const expectedRow = expectedMap.get(record.number);
    check(expectedRow !== undefined, "expected captured pull request");
    check(record.expected_head === expectedRow.headSha, "captured immutable head");
    check(record.roster_base === expectedRow.baseSha, "recorded earlier base observation");
    check(record.status === "PINNED_CHANGED_FILES_COMPLETE", "completed source read");
    check(record.source_files_read === true, "source read flag");
    check(record.before.head === record.expected_head, "first actual head");
    check(record.after.head === record.expected_head, "second actual head");
    check(record.before.base === record.after.base, "stable actual comparison base");
    check(record.before.changed_files === record.after.changed_files, "stable actual file count");
    check(record.files.length === record.before.changed_files, "complete file count");
    check(new Set(record.files.map(file => file.filename)).size === record.files.length,
      "unique changed filenames");
    if (record.before.base !== record.roster_base) changedBases++;
    filenames += record.files.length;
    for (const file of record.files) {
      check(/^[0-9a-f]{40}$/.test(file.sha), "actual changed-file object");
      for (const name of [file.filename, file.previous_filename].filter(Boolean)) {
        if (/^(proofs|reductions|statements)\/(oeis-a262982|Green14\.W_3_15)/.test(name)) {
          matches.push({number: record.number, path: name, status: file.status});
        }
      }
    }
  }
  return {
    valid: true,
    range: roster.range,
    captured_versions: roster.count,
    checked_priority_versions: records.length,
    remaining_versions: roster.count - records.length,
    filenames,
    earlier_base_observation_changed: changedBases,
    family_matches: matches,
    complete_interval_clearance: false
  };
}

if (typeof module !== "undefined") {
  module.exports = {verifyPinnedChangedFiles};
  if (require.main === module) {
    const fs = require("node:fs");
    const path = require("node:path");
    const directory = process.argv[2] || __dirname;
    const read = name => JSON.parse(fs.readFileSync(path.join(directory, name), "utf8"));
    const records = read("priority-changed-files.json");
    console.log(JSON.stringify(verifyPinnedChangedFiles(read("roster.json"), records.records), null, 2));
  }
}
