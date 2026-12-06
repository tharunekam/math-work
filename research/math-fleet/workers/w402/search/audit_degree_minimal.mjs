import { readFileSync } from "node:fs";
import { createHash } from "node:crypto";
import { pathToFileURL } from "node:url";
import { auditSubset } from "./audit_subset_source.mjs";

function highAdjacent(host) {
  let high = 0;
  for (const [point, neighbors] of host.entries()) {
    let remaining = neighbors;
    for (let seen = 0; seen < 3 && remaining; seen++) remaining &= remaining - 1;
    if (remaining) high |= 1 << point;
  }
  for (let remaining = high; remaining; remaining &= remaining - 1) {
    const point = 31 - Math.clz32(remaining & -remaining);
    if ((host[point] & high) !== 0) return true;
  }
  return false;
}

export function evaluateDegreeMinimal(source, distance) {
  const edges = [], branches = [], terminals = [];
  const result = auditSubset(source, distance, {
    sharedLayers: true,
    onReference(index, child, _size, host) {
      if (!highAdjacent(host)) (edges[index] ??= []).push(child);
    },
    onExtension(index, host) {
      branches[index] = (branches[index] ?? 0) + 1;
      if (highAdjacent(host)) terminals[index] = (terminals[index] ?? 0) + 1;
    },
  });
  const reached = new Set([result.root]);
  for (let index = result.root; index >= 0; index--) {
    if (!reached.has(index)) continue;
    for (const child of edges[index] ?? []) {
      if (child >= index) throw Error("a backward edge was expected");
      reached.add(child);
    }
  }
  if (branches.reduce((sum, count) => sum + count, 0) !== result.branch_witnesses) {
    throw Error("enumerated extension count disagrees with witness count");
  }
  return {
    d: distance,
    original_rows: result.rows,
    remaining_rows: reached.size,
    original_branches: result.branch_witnesses,
    remaining_branches: [...reached].reduce((sum, i) => sum + (branches[i] ?? 0), 0),
    additional_terminals: [...reached].reduce((sum, i) => sum + (terminals[i] ?? 0), 0),
  };
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  const [, , path, rawDistance] = process.argv;
  const distance = Number(rawDistance);
  if (!path || !Number.isInteger(distance) || distance < 2 || distance > 9) {
    throw Error("usage: node audit_degree_minimal.mjs <original-paired-source.lean> <distance>");
  }
  const bytes = readFileSync(path);
  const source = new TextDecoder("utf-8", {fatal:true}).decode(bytes);
  console.log(JSON.stringify({
    sha256: createHash("sha256").update(bytes).digest("hex"),
    ...evaluateDegreeMinimal(source, distance),
  }, null, 2));
}
