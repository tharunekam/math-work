"use strict";

const fs = require("node:fs");
const crypto = require("node:crypto");

function verifySpokeTable(source) {
  const maskDefinition = source.match(/private def spokeMasks : List ℕ := (\[[^\n]+\])/);
  const colorDefinition = source.match(/private def spokeColors : List \(ℕ × ℕ\) :=\s*(\[[^\n]+\])/);
  if (!maskDefinition || !colorDefinition) throw Error("Expected source definitions are missing");
  const masks = JSON.parse(maskDefinition[1]);
  const rows = Array.from(colorDefinition[1].matchAll(/\((\d+),(\d+)\)/g),
    match => ({mask: Number(match[1]), color: Number(match[2])}));
  const expectedMasks = Array.from({length: 6}, (_, j) => 4096 + 2 ** (2 * j) + 2 ** (2 * j + 1));
  if (JSON.stringify(masks) !== JSON.stringify(expectedMasks)) throw Error("Canonical spoke coordinates differ");
  if (rows.length !== 66 || new Set(rows.map(row => row.mask)).size !== 66) throw Error("Table size or uniqueness failed");
  const rowsByMask = new Map(rows.map(row => [row.mask, row]));
  const large = new Set(masks);
  for (const row of rows) {
    if (!Number.isInteger(row.color) || row.color < 0 || row.color >= 13) throw Error("Color bound failed");
    if (!Number.isInteger(row.mask) || row.mask < 1 || row.mask >= 8192) throw Error("Point mask bound failed");
    const tips = Array.from({length: 12}, (_, i) => i).filter(i => row.mask & 2 ** i);
    if (tips.length !== 2 || (!large.has(row.mask) && (row.mask & 4096))) throw Error("Unexpected row shape");
    if (row.color !== (tips[0] + tips[1]) % 13) throw Error("Endpoint-sum color formula failed");
    for (const other of rows) {
      if (row.mask !== other.mask && row.color === other.color && (row.mask & other.mask)) {
        throw Error("Equal-color rows intersect");
      }
    }
  }
  let coveredPairs = 0;
  let freePairs = 0;
  for (let i = 0; i < 13; i++) {
    for (let j = 0; j < i; j++) {
      const pair = 2 ** i + 2 ** j;
      const containing = masks.filter(mask => (mask & pair) === pair);
      if (containing.length > 1) throw Error("Pair occurs on two distinct large lines");
      if (containing.length === 1) {
        coveredPairs++;
        if (rowsByMask.has(pair)) throw Error("A covered pair was retained as a separate line");
      } else {
        freePairs++;
        if (!rowsByMask.has(pair)) throw Error("Free pair missing");
      }
    }
  }
  for (const mask of masks) if (!rowsByMask.has(mask)) throw Error("Large line missing");
  const nonconcurrentExcess = [2, 3, 4, 5].map(m => ({pencil_lines:m, excess_lower_bound:m-1+(6-m)*m}));
  if (nonconcurrentExcess.some(row => row.excess_lower_bound < 9)) throw Error("Incidence-excess bound failed");
  return {
    status:"PASSED_INDEPENDENT_FINITE_REPLAY",
    points:13, large_lines:6, covered_pairs:coveredPairs, free_pairs:freePairs,
    table_rows:rows.length, colors:13, endpoint_sum_modulus:13,
    spoke_colors:masks.map(mask => rowsByMask.get(mask).color),
    pair_coverage_complete:coveredPairs+freePairs===78,
    equal_color_intersections:0, nonconcurrent_excess:nonconcurrentExcess,
    full_support:13, incidence_upper_bound:21,
    verification_scope:"Exact source-parsed finite coloring table and four incidence-excess arithmetic cases. Native Lean target acceptance is pending."
  };
}

const filename = process.argv[2];
if (!filename) throw Error("Pass the exact registered E19 H1 Lean source path");
const bytes = fs.readFileSync(filename);
const digest = crypto.createHash("sha256").update(bytes).digest("hex");
if (digest !== "642c6ebcd29695ba43c4670922a5c5f79f6771ee3a3d378ef867e40edc467a46") {
  throw Error("Registered source SHA256 differs");
}
const receipt = {source_sha256:digest, ...verifySpokeTable(bytes.toString("utf8"))};
process.stdout.write(JSON.stringify(receipt, null, 2) + "\n");
