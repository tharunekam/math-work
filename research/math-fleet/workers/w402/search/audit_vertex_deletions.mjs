import { readFileSync } from "node:fs";
import { createHash } from "node:crypto";
import { pathToFileURL } from "node:url";
import { auditSubset } from "./audit_subset_source.mjs";

function bitCount(bits) {
  bits -= (bits >>> 1) & 0x55555555;
  bits = (bits & 0x33333333) + ((bits >>> 2) & 0x33333333);
  return (((bits + (bits >>> 4)) & 0x0f0f0f0f) * 0x01010101) >>> 24;
}

function first(bits) {
  return 31 - Math.clz32(bits & -bits);
}

/** Each removed vertex is saturated in every completion. Outside the removed
 * set, subtract exactly the known incident edges from a safe degree floor.
 * The actual completion can have extra vertices, all ordinary and unaffected.
 */
export function findDeletion(host, maxSize) {
  const n = host.length, universe = (1 << n) - 1;
  const degree = host.map(bitCount);
  let high = 0;
  for (let v = 0; v < n; v++) if (degree[v] >= 4) high |= 1 << v;
  for (let mask = high; mask; mask &= mask - 1) {
    if (host[first(mask)] & high) return {kind: "high"};
  }
  const saturated = [];
  for (let v = 0; v < n; v++) {
    const nearMark = (host[v] & 3) !== 0;
    if (v < 2 && degree[v] > 2 || v >= 2 && nearMark && degree[v] > 3) {
      return {kind: "overfull"};
    }
    if (v < 2 && degree[v] === 2 || v >= 2 && degree[v] === 3 && (host[v] & (3 | high))) {
      saturated.push(v);
    }
  }

  function paysForDeletion(removed) {
    if (removed === universe) return false;
    let boundary = 0;
    for (let mask = removed; mask; mask &= mask - 1) boundary |= host[first(mask)];
    boundary &= ~removed;
    let spareMarks = 2 - bitCount(3 & ~removed & ~boundary);
    for (let mask = boundary; mask; mask &= mask - 1) {
      const v = first(mask);
      const lower = Math.max(v < 2 ? 2 : 3, degree[v]) - bitCount(host[v] & removed);
      if (lower < 2) return false;
      if (lower === 2 && --spareMarks < 0) return false;
    }
    return true;
  }

  function choose(count, start, mask) {
    if (count === 0) return paysForDeletion(mask) ? mask : 0;
    for (let i = start; i <= saturated.length - count; i++) {
      const choice = choose(count - 1, i + 1, mask | (1 << saturated[i]));
      if (choice) return choice;
    }
    return 0;
  }

  for (let size = 1; size <= Math.min(maxSize, saturated.length); size++) {
    const mask = choose(size, 0, 0);
    if (mask) return {kind: "delete" + size, mask};
  }
  return null;
}

export function measureDeletions(source, distance, maxSize) {
  const edges = [], branches = [], byKind = [], examples = {};
  let current = null;
  const result = auditSubset(source, distance, {
    sharedLayers: true,
    onExtension(row, host) {
      current = findDeletion(host, maxSize);
      branches[row] = (branches[row] ?? 0) + 1;
      if (!current) return;
      const tally = byKind[row] ??= {};
      tally[current.kind] = (tally[current.kind] ?? 0) + 1;
      examples[current.kind] ??= {row, graph: host, mask: current.mask};
    },
    onReference(row, child) {
      if (!current) (edges[row] ??= []).push(child);
    },
  });
  const reachable = new Set([result.root]);
  for (let row = result.root; row >= 0; row--) {
    if (reachable.has(row)) for (const child of edges[row] ?? []) reachable.add(child);
  }
  const counts = {};
  let leaves = 0;
  for (const row of reachable) {
    leaves += branches[row];
    for (const [kind, count] of Object.entries(byKind[row] ?? {})) {
      counts[kind] = (counts[kind] ?? 0) + count;
    }
  }
  return {d: distance, reach: reachable.size, leaves, counts, examples};
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  const [, , path, distanceText, sizeText] = process.argv;
  const distance = Number(distanceText), maxSize = Number(sizeText ?? 5);
  if (!path || !Number.isInteger(distance) || distance < 2 || distance > 9 ||
      !Number.isInteger(maxSize) || maxSize < 1 || maxSize > 21) {
    throw Error("usage: node audit_vertex_deletions.mjs <original.lean> <distance> [max-size]");
  }
  const bytes = readFileSync(path);
  const source = new TextDecoder("utf-8", {fatal: true}).decode(bytes);
  console.log(JSON.stringify({sha256: createHash("sha256").update(bytes).digest("hex"),
    ...measureDeletions(source, distance, maxSize)}, null, 2));
}
