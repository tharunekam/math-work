"use strict";

function requireTrue(condition, message) {
  if (!condition) throw new Error(message);
}

function verifyRecords(pulls, searches, roster) {
  const start = roster.range[0];
  const end = roster.range[1];
  requireTrue(JSON.stringify(pulls.range) === JSON.stringify(roster.range), "pull range");
  requireTrue(JSON.stringify(searches.range) === JSON.stringify(roster.range), "search range");
  requireTrue(roster.status === "METADATA_CAPTURED_SOURCE_READS_PENDING", "scope status");
  requireTrue(roster.source_files_read === false, "source reads remain pending");

  const observed = new Map();
  const windowResults = [];
  const windows = new Set(searches.pages.map(page => page.window_index));
  for (const window of [...windows].sort((a, b) => a - b)) {
    const pages = searches.pages.filter(page => page.window_index === window)
      .sort((a, b) => a.page - b.page);
    const count = pages[0].total_count;
    requireTrue(count <= 1000, "search result ceiling");
    requireTrue(pages.length === Math.ceil(count / 100), "complete search pagination");
    const numbers = new Set();
    for (let index = 0; index < pages.length; index++) {
      const page = pages[index];
      requireTrue(page.page === index + 1, "search page order");
      requireTrue(page.total_count === count, "stable search count");
      requireTrue(page.incomplete_results === false, "complete search result");
      requireTrue(page.query === pages[0].query, "consistent search query");
      requireTrue(page.url.endsWith("&per_page=100&page=" + page.page), "exact page URL");
      const expectedLength = Math.min(100, count - index * 100);
      requireTrue(page.items.length === expectedLength, "exact page size");
      for (const item of page.items) {
        requireTrue(item.updatedAt >= start && item.updatedAt <= end, "bounded search item");
        requireTrue(!numbers.has(item.number), "duplicate item within a search window");
        numbers.add(item.number);
        observed.set(item.number, item);
      }
    }
    requireTrue(numbers.size === count, "complete unique search count");
    windowResults.push({window, count});
  }
  for (const page of searches.superseded_pages) {
    requireTrue(page.incomplete_results === false, "valid earlier observation");
    requireTrue(page.page === 1, "retained first page");
    for (const item of page.items) {
      requireTrue(item.updatedAt >= start && item.updatedAt <= end, "earlier bounded item");
      observed.set(item.number, item);
    }
  }

  const heads = new Map();
  for (let index = 0; index < pulls.pages.length; index++) {
    const page = pulls.pages[index];
    requireTrue(page.url.endsWith("&per_page=100&page=" + (index + 1)), "pull page order");
    requireTrue(page.url.includes("?state=all&sort=updated&direction=desc&"), "all-title pull query");
    requireTrue(page.rows.length <= 100, "pull page size");
    for (let rowIndex = 0; rowIndex < page.rows.length; rowIndex++) {
      const row = page.rows[rowIndex];
      requireTrue(/^[0-9a-f]{40}$/.test(row.headSha), "actual head SHA");
      requireTrue(/^[0-9a-f]{40}$/.test(row.baseSha), "actual base SHA");
      requireTrue(row.state === "open" || row.state === "closed", "actual pull state");
      if (rowIndex > 0) {
        requireTrue(page.rows[rowIndex - 1].updatedAt >= row.updatedAt, "descending pull order");
      }
      const values = heads.get(row.number) || [];
      if (!values.some(value => value.headSha === row.headSha)) values.push(row);
      heads.set(row.number, values);
    }
  }
  requireTrue(pulls.pages.at(-1).rows.some(row => row.updatedAt < start), "lower boundary crossed");

  const expected = [];
  for (const [number, observation] of observed) {
    requireTrue(heads.has(number), "every captured PR has an actual head");
    for (const row of heads.get(number)) {
      requireTrue(row.updatedAt === observation.updatedAt, "head and search timestamps agree");
      requireTrue(row.title === observation.title, "head and search titles agree");
      expected.push(row);
    }
  }
  expected.sort((a, b) => a.number - b.number || a.headSha.localeCompare(b.headSha));
  requireTrue(JSON.stringify(expected) === JSON.stringify(roster.rows), "exact roster reconstruction");
  requireTrue(expected.length === roster.count, "declared version count");
  return {
    valid: true,
    range: roster.range,
    versions: expected.length,
    unique_pull_requests: observed.size,
    complete_search_windows: windowResults,
    rejected_requests_excluded: searches.rejected_requests.length,
    source_files_read: false
  };
}

if (typeof module !== "undefined") {
  module.exports = {verifyRecords};
  if (require.main === module) {
    const fs = require("node:fs");
    const path = require("node:path");
    const crypto = require("node:crypto");
    const directory = process.argv[2] || __dirname;
    const manifest = JSON.parse(fs.readFileSync(path.join(directory, "manifest.json"), "utf8"));
    for (const [name, expected] of Object.entries(manifest.git_blobs)) {
      const raw = fs.readFileSync(path.join(directory, name));
      const prefix = Buffer.from("blob " + raw.length + "\0");
      const actual = crypto.createHash("sha1").update(prefix).update(raw).digest("hex");
      requireTrue(actual === expected, "immutable Git blob " + name);
    }
    const read = name => JSON.parse(fs.readFileSync(path.join(directory, name), "utf8"));
    const result = verifyRecords(read("pulls-pages.json"), read("search-pages.json"), read("roster.json"));
    console.log(JSON.stringify(result, null, 2));
  }
}
