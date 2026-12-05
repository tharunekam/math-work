import { readFileSync, writeFileSync } from "node:fs";
import { additionalTargets, finiteMissing, shiftFor, offsetsFor, triangular } from "./model.mjs";


const triangle = n => n * (n - 1) / 2;
function inside(n, edgeMode, attachmentMode) {
  const edges = edgeMode === 2 ? triangle(n) : edgeMode === 1 && n >= 2 ? 1 : 0;
  const attachments = attachmentMode === 2 ? n : attachmentMode === 1 && n > 0 ? 1 : 0;
  return edges + attachments;
}
function cross(a, b, mode) {
  return mode === 2 ? a * b : mode === 1 && a > 0 && b > 0 ? 1 : 0;
}
function ranges(values) {
  const parts = [];
  let start = values[0];
  let end = start;
  for (const value of values.slice(1)) {
    if (value === end + 1) {
      end = value;
      continue;
    }
    parts.push(start === end ? String(start) : start + "-" + end);
    start = end = value;
  }
  parts.push(start === end ? String(start) : start + "-" + end);
  return parts.join(";");
}

function search(missing, thirdSize, maximumClassSize) {
  const targets = Object.keys(missing).map(Number).sort((a, b) => a - b);
  if (targets.length === 0) return { rows: [], missing };
  const words = Math.ceil(targets.length / 32);
  const targetIndex = new Int32Array(targets.at(-1) + 1).fill(-1);
  targets.forEach((target, i) => { targetIndex[target] = i; });
  const maximumTotal = Object.values(missing).reduce((n, totals) => Math.max(n, totals.at(-1) ?? 0), 0);
  const needed = Array(maximumTotal + 1).fill(null);
  const count = new Uint16Array(maximumTotal + 1);
  let outstanding = 0;
  for (let i = 0; i < targets.length; i++) {
    for (const total of missing[targets[i]]) {
      needed[total] ??= new Uint32Array(words);
      needed[total][i >>> 5] |= 1 << (i & 31);
      count[total]++;
      outstanding++;
    }
  }
  const rows = [];
  const thirdOptions = thirdSize === 0 ? [0] : thirdSize === 1 ? [0, 3, 6] : [0,1,2,3,4,5,6,7,8];
  const crossOptions = thirdSize === 0 ? [0] : [0,1,2];

  // Exchanging the first two classes preserves the palette spectrum.
  for (let first = 0; first < 9 && outstanding; first++) {
    for (let second = 0; second <= first && outstanding; second++) {
      for (let between = 0; between < 3 && outstanding; between++) {
        for (const third of thirdOptions) {
          for (const firstThird of crossOptions) {
            for (const secondThird of crossOptions) {
              if (!outstanding) break;
              const encoded = first + 9 * second + 81 * third + 729 * between +
                2187 * firstThird + 6561 * secondThird;
              const firstValues = Array.from({length: maximumClassSize + 1},
                (_, n) => 1 + inside(n, first % 3, Math.floor(first / 3)));
              const secondValues = Array.from({length: maximumClassSize + 1},
                (_, n) => inside(n, second % 3, Math.floor(second / 3)));
              const thirdValues = Array.from({length: thirdSize + 1},
                (_, n) => inside(n, third % 3, Math.floor(third / 3)));
              const fullMaximum = firstValues.at(-1) + secondValues.at(-1) +
                thirdValues.at(-1) + cross(maximumClassSize, maximumClassSize, between) +
                cross(maximumClassSize, thirdSize, firstThird) +
                cross(maximumClassSize, thirdSize, secondThird);
              if (fullMaximum <= targets[0]) continue;

              // For a given target, no valid prefix may reach its first b-coordinate.
              const firstForbidden = new Uint16Array(targets.length).fill(maximumClassSize + 1);
              const nextAtCutoff = new Int32Array(targets.length);
              const cutoffs = new Int32Array(maximumClassSize + 1);
              for (let a = 0; a <= maximumClassSize; a++) {
                const values = Array.from({length: thirdSize + 1}, (_, d) =>
                  Array.from({length: maximumClassSize + 1}, (_, b) =>
                    firstValues[a] + secondValues[b] + thirdValues[d] +
                    cross(a, b, between) + cross(a, d, firstThird) +
                    cross(b, d, secondThird)));
                for (const layer of values) {
                  for (let b = 0; b <= maximumClassSize; b++) {
                    const palette = layer[b];
                    if (palette >= targetIndex.length) break;
                    const i = targetIndex[palette];
                    if (i >= 0 && b < firstForbidden[i]) firstForbidden[i] = b;
                  }
                }
                const avoided = new Uint32Array(words);
                cutoffs.fill(-1);
                for (let i = 0; i < targets.length; i++) {
                  const cutoff = firstForbidden[i];
                  if (cutoff === 0) continue;
                  avoided[i >>> 5] |= 1 << (i & 31);
                  if (cutoff <= maximumClassSize) {
                    nextAtCutoff[i] = cutoffs[cutoff];
                    cutoffs[cutoff] = i;
                  }
                }
                for (let b = 0; b <= maximumClassSize; b++) {
                  for (let i = cutoffs[b]; i >= 0; i = nextAtCutoff[i]) {
                    avoided[i >>> 5] &= ~(1 << (i & 31));
                  }
                  const total = values[thirdSize][b];
                  if (total > maximumTotal) break;
                  if (!count[total] || a + b + thirdSize === 0 || a + b + thirdSize > 2 * total) continue;
                  const covered = [];
                  for (let word = 0; word < words; word++) {
                    let bits = (avoided[word] & needed[total][word]) >>> 0;
                    needed[total][word] &= ~bits;
                    while (bits) {
                      const bit = 31 - Math.clz32(bits & -bits);
                      covered.push(targets[(word << 5) + bit]);
                      bits = (bits & (bits - 1)) >>> 0;
                    }
                  }
                  if (covered.length) {
                    rows.push([total, a, b, thirdSize, encoded, ranges(covered)].join(","));
                    count[total] -= covered.length;
                    outstanding -= covered.length;
                  }
                }
              }
            }
          }
        }
      }
    }
  }
  const unresolved = {};
  for (let total = 0; total < count.length; total++) {
    if (!count[total]) continue;
    for (let i = 0; i < targets.length; i++) {
      if (needed[total][i >>> 5] & (1 << (i & 31))) {
        (unresolved[targets[i]] ??= []).push(total);
      }
    }
  }
  return {rows, missing: unresolved};
}

function initialCases() {
  const missing = {};
  for (const target of additionalTargets) {
    const shift = shiftFor(target);
    missing[target] = finiteMissing.filter(k => k + shift > target).map(k => k + shift);
  }
  return missing;
}

function useEarlierTemplates(missing) {
  const wantedByTotal = {};
  for (const [target, totals] of Object.entries(missing)) {
    for (const total of totals) (wantedByTotal[total] ??= []).push(Number(target));
  }
  const rows = [];
  const text = readFileSync(new URL("../bounded-nine-sweep/homogeneous.csv", import.meta.url), "utf8");
  const earlier = text.trimEnd().split("\n").slice(1);
  for (const line of earlier) {
    const [total, a, b, d, encoded] = line.split(",").slice(0, 5).map(Number);
    const wanted = wantedByTotal[total];
    if (d === 0 || !wanted?.length) continue;
    const modes = Array.from({length: 9}, (_, i) => Math.floor(encoded / 3 ** i) % 3);
    const largest = Math.max(...wanted);
    const attained = new Uint8Array(largest + 1);
    for (let x = 0; x <= a; x++) {
      for (let y = 0; y <= b; y++) {
        for (let z = 0; z <= d; z++) {
          const palette = 1 + inside(x, modes[0], modes[1]) + inside(y, modes[2], modes[3]) +
            inside(z, modes[4], modes[5]) + cross(x, y, modes[6]) +
            cross(x, z, modes[7]) + cross(y, z, modes[8]);
          if (palette <= largest) attained[palette] = 1;
        }
      }
    }
    const covered = wanted.filter(target => !attained[target]);
    if (covered.length) {
      covered.sort((x, y) => x - y);
      rows.push([total, a, b, d, encoded, ranges(covered)].join(","));
      wantedByTotal[total] = wanted.filter(target => attained[target]);
    }
  }
  const unresolved = {};
  for (const [total, targets] of Object.entries(wantedByTotal)) {
    for (const target of targets) (unresolved[target] ??= []).push(Number(total));
  }
  return {rows, missing: unresolved};
}
function inducedCatalog() {
  let seed = 1837639;
  function random() {
    seed = (Math.imul(seed, 1664525) + 1013904223) >>> 0;
    return seed / 4294967296;
  }
  function bestIndices(weights, size) {
    return weights.map((weight, index) => [weight + random() * 0.001, index])
      .sort((a, b) => b[0] - a[0]).slice(0, size).map(entry => entry[1])
      .sort((a, b) => a - b);
  }
  const bases = [7, 13, 21, 31, 35].map(order => {
    const shifts = offsetsFor(order);
    const adjacency = Array.from({length: order}, () => new Uint8Array(order));
    for (let row = 0; row < order; row++) {
      for (const shift of shifts) adjacency[row][(row + shift) % order] = 1;
    }
    return {order, shifts, adjacency};
  });
  const results = [{order: 1, shifts: [0], left: [], right: [], edges: 0}];
  for (let total = 1; total <= 70; total++) {
    let best = results[total - 1];
    for (const {order, shifts, adjacency} of bases) {
      const half = Math.floor(total / 2);
      for (let a = Math.max(1, half - 2); a <= Math.min(order, half); a++) {
        const b = Math.min(order, total - a);
        for (let trial = 0; trial < 12; trial++) {
          let left = bestIndices(Array(order).fill(1), a);
          let right = bestIndices(Array(order).fill(1), b);
          for (let round = 0; round < 6; round++) {
            left = bestIndices(adjacency.map(row => right.reduce((sum, j) => sum + row[j], 0)), a);
            right = bestIndices(Array.from({length: order}, (_, j) =>
              left.reduce((sum, i) => sum + adjacency[i][j], 0)), b);
          }
          const edges = left.reduce((sum, i) =>
            sum + right.reduce((n, j) => n + adjacency[i][j], 0), 0);
          if (edges > best.edges) best = {order, shifts, left, right, edges};
        }
      }
    }
    results.push(best);
  }
  return results;
}
function fillWithBins(missing, catalog) {
  const realizations = new Map();
  for (let n = 0; n < 180; n++) {
    const available = Math.floor(n / 2);
    let graph = catalog[Math.min(available, catalog.length - 1)];
    for (let order = 1; order <= Math.floor(available / 2); order++) {
      const shifts = offsetsFor(order);
      const edges = order * shifts.length;
      if (edges > graph.edges) {
        const vertices = Array.from({length: order}, (_, i) => i);
        graph = {order, shifts, left: vertices, right: vertices, edges};
      }
    }
    for (let edges = 0; edges <= graph.edges; edges++) {
      const palette = triangular(n) - 2 * edges;
      if (!realizations.has(palette)) realizations.set(palette, {n, edges, graph});
    }
  }
  const witness = [];
  const unresolved = {};
  for (const [key, totals] of Object.entries(missing)) {
    const target = Number(key);
    const shift = shiftFor(target);
    for (const total of totals) {
      const realization = realizations.get(total - shift);
      if (realization) witness.push({target, total, shift, ...realization});
      else (unresolved[target] ??= []).push(total);
    }
  }
  return {witness, missing: unresolved};
}

function searchFew(missing, maximumClassSize, thirdSize = 2) {
  const rows = [];
  const unresolved = {};
  for (const [key, totals] of Object.entries(missing)) {
    const target = Number(key);
    const remaining = new Set(totals);
    for (let first = 0; first < 9 && remaining.size; first++) {
      for (let second = 0; second <= first && remaining.size; second++) {
        for (let between = 0; between < 3 && remaining.size; between++) {
          for (let third = 0; third < 9 && remaining.size; third++) {
            for (let firstThird = 0; firstThird < 3 && remaining.size; firstThird++) {
              for (let secondThird = 0; secondThird < 3 && remaining.size; secondThird++) {
                const encoded = first + 9 * second + 81 * third + 729 * between +
                  2187 * firstThird + 6561 * secondThird;
                let largestSafe = maximumClassSize;
                for (let a = 0; a <= maximumClassSize && largestSafe >= 0 && remaining.size; a++) {
                  const bases = Array.from({length: thirdSize + 1}, (_, d) =>
                    1 + inside(a, first % 3, Math.floor(first / 3)) +
                    inside(d, third % 3, Math.floor(third / 3)) + cross(a, d, firstThird));
                  function indexFor(palette, d) {
                    const base = bases[d];
                    if (base === palette) return 0;
                    const atOne = base + inside(1, second % 3, Math.floor(second / 3)) +
                      cross(a, 1, between) + cross(1, d, secondThird);
                    if (atOne === palette) return 1;
                    const edgeMode = second % 3;
                    const attachmentMode = Math.floor(second / 3);
                    const linear = (attachmentMode === 2 ? 1 : 0) +
                      (between === 2 ? a : 0) + (secondThird === 2 ? d : 0);
                    const constant = base + (edgeMode === 1 ? 1 : 0) +
                      (attachmentMode === 1 ? 1 : 0) +
                      (between === 1 && a > 0 ? 1 : 0) +
                      (secondThird === 1 && d > 0 ? 1 : 0);
                    let estimate;
                    if (edgeMode === 2) {
                      const coefficient = 2 * linear - 1;
                      const discriminant = coefficient * coefficient + 8 * (palette - constant);
                      if (discriminant < 0) return -1;
                      estimate = Math.floor((Math.sqrt(discriminant) - coefficient) / 2);
                    } else {
                      if (linear === 0) return constant === palette ? 2 : -1;
                      estimate = Math.floor((palette - constant) / linear);
                    }
                    for (let b = Math.max(2, estimate - 1); b <= Math.min(maximumClassSize, estimate + 1); b++) {
                      const actual = base + inside(b, edgeMode, attachmentMode) +
                        cross(a, b, between) + cross(b, d, secondThird);
                      if (actual === palette) return b;
                    }
                    return -1;
                  }
                  for (let d = 0; d <= thirdSize; d++) {
                    const firstHit = indexFor(target, d);
                    if (firstHit >= 0) largestSafe = Math.min(largestSafe, firstHit - 1);
                  }
                  if (largestSafe < 0) break;
                  for (const total of remaining) {
                    const b = indexFor(total, thirdSize);
                    if (b < 0 || b > largestSafe || a + b + thirdSize > 2 * total) continue;
                    rows.push([total, a, b, thirdSize, encoded, target].join(","));
                    remaining.delete(total);
                  }
                }
              }
            }
          }
        }
      }
    }
    if (remaining.size) unresolved[target] = [...remaining];
  }
  return {rows, missing: unresolved};
}

function writeCheckpoint(rows, missing) {
  writeFileSync(new URL("./candidate-homogeneous.csv", import.meta.url),
    "total,a,b,d,modes_base3,targets\n" + rows.join("\n") + "\n");
  writeFileSync(new URL("./remaining.json", import.meta.url), JSON.stringify(missing) + "\n");
}

const first = search(initialCases(), 0, 260);
const rows = [...first.rows];
writeCheckpoint(rows, first.missing);
const earlier = useEarlierTemplates(first.missing);
rows.push(...earlier.rows);
writeCheckpoint(rows, earlier.missing);
const singleton = search(earlier.missing, 1, 180);
rows.push(...singleton.rows);
writeCheckpoint(rows, singleton.missing);

const bins = fillWithBins(singleton.missing, inducedCatalog());
writeFileSync(new URL("./candidate-bins.json", import.meta.url), JSON.stringify(bins.witness) + "\n");
const pairedMarker = searchFew(bins.missing, 220, 2);
rows.push(...pairedMarker.rows);
writeCheckpoint(rows, pairedMarker.missing);
const final = searchFew(pairedMarker.missing, 220, 3);
rows.push(...final.rows);
writeCheckpoint(rows, final.missing);
console.log(JSON.stringify({
  homogeneousGraphs: rows.length,
  binGraphs: bins.witness.length,
  remaining: Object.values(final.missing).reduce((sum, totals) => sum + totals.length, 0)
}));
