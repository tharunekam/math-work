import { fileURLToPath } from "node:url";
import { eventsFrom } from "./rectangle_interval_squares.mjs";

export function pairedAreaPartitions() {
  const leftAreas = [];
  const rightByArea = new Map();
  for (let subset = 0; subset < 4096; subset++) {
    let left = 0;
    let right = 0;
    for (let index = 0; index < 12; index++) {
      if (subset & (1 << index)) {
        left += (index + 1) ** 2;
        right += (index + 13) ** 2;
      }
    }
    leftAreas.push(left);
    if (!rightByArea.has(right)) rightByArea.set(right, []);
    rightByArea.get(right).push(subset);
  }
  const partitions = [];
  for (let left = 0; left < 4096; left++) {
    for (const right of rightByArea.get(2450 - leftAreas[left]) ?? []) {
      const mask = (right << 12) | left;
      if (!(mask & (1 << 23))) continue;
      const complement = 0xffffff ^ mask;
      let count = 0;
      for (let bits = mask; bits; bits &= bits - 1) count++;
      partitions.push({ mask, complement, count });
    }
  }
  partitions.sort((a, b) =>
    Math.min(a.count, 24 - a.count) - Math.min(b.count, 24 - b.count));
  return partitions;
}

function validateControl(result) {
  if (result.status !== "witness") throw new Error("A positive control was not realized");
  const cells = new Uint8Array(result.width * result.height);
  const labels = new Set();
  let mask = 0n;
  for (const [label, x, y, width, height] of result.solution) {
    if (![label, x, y, width, height].every(Number.isSafeInteger) ||
        Math.min(width, height) !== label || Math.max(width, height) !== 2 * label ||
        labels.has(label) || x < 0 || y < 0 ||
        x + width > result.width || y + height > result.height) {
      throw new Error("Invalid control domino");
    }
    if (result.height === 2 * result.width && y < result.width && y + height > result.width) {
      throw new Error("A control domino crosses between the two squares");
    }
    labels.add(label);
    mask |= 1n << BigInt(label - 1);
    for (let row = y; row < y + height; row++) {
      for (let column = x; column < x + width; column++) {
        if (cells[row * result.width + column]++) throw new Error("Overlapping control dominoes");
      }
    }
  }
  if (mask.toString(16) !== result.mask || cells.some(value => value !== 1)) {
    throw new Error("A positive control has a different inventory or an uncovered cell");
  }
}

export function replayPairedPrefix48() {
  const positiveCases = [
    [34, "16f7"], [36, "203cf"], [48, "924bb"], [54, "93cb7"],
    [56, "acc66"], [56, "219ac6"], [62, "52925e"], [64, "7f88a"]
  ];
  const controls = positiveCases.map(([side, mask]) => eventsFrom(side, side, mask, 2000000, true));
  controls.push(eventsFrom(528, 1056,
    "88000000400000002208000010000208288008208408a0800a00400", 10000, true));
  controls.forEach(validateControl);

  const partitions = pairedAreaPartitions();
  const rows = [];
  let visits = 0;
  for (const partition of partitions) {
    const mask = partition.count <= 12 ? partition.mask : partition.complement;
    const other = 0xffffff ^ mask;
    const result = eventsFrom(70, 70, mask.toString(16), 30000, true);
    if (result.status !== "excluded") {
      throw new Error("Partition still needs investigation " + mask.toString(16) +
        " " + JSON.stringify(result));
    }
    visits += result.visits;
    rows.push([mask.toString(16), other.toString(16), result.visits, result.roots,
      result.pruned, result.cacheHits, result.complete, result.geoNodes]);
  }
  return {
    problem: "mo-314229",
    scope: "The dominoes k by 2k, one for each k from 1 through 24, cannot form two 70 by 70 squares.",
    implication: "This excludes the corresponding grouping of the first 48 oblongs into adjacent pairs and two 140 by 140 squares.",
    prior: {
      file: "seven-domino-squares-prefix24-48.json",
      algorithm_commit: "a4c69c1f5df5555397b7c1d48fc0120f9254aacf",
      note: "The earlier native classification also uses a complementary stripe-balance filter. This replay independently enumerates all exact half-area partitions."
    },
    partition_rule: "Choose a subset of 1..24 with sum of squared scales 2450. Require it to contain 24 to represent each unordered partition once. Check a half with at most 12 dominoes.",
    symmetry: "For each single square, diagonal reflection makes its largest domino vertical. All starting coordinates remain unrestricted.",
    memoization: "A projection state is cached only if no coordinate-realization test occurred in its descendants.",
    command: "node verify_paired_prefix48.mjs",
    partitions: partitions.length,
    fully_excluded: rows.length,
    interval_nodes: visits,
    complete_projections: rows.reduce((total, row) => total + row[6], 0),
    coordinate_nodes: rows.reduce((total, row) => total + row[7], 0),
    controls,
    columns: ["checked_mask", "other_mask", "interval_nodes", "first_rows",
      "projection_prunes", "memo_hits", "complete_projections", "coordinate_nodes"],
    rows
  };
}

if (process.argv[1] === fileURLToPath(import.meta.url)) {
  console.log(JSON.stringify(replayPairedPrefix48()));
}
