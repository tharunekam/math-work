"use strict";

// Run with Node.js. The program prints its complete deterministic JSON certificate.
// All coordinates, squared distances, masks, and matrix ranks are exact.

function squaredDistance(a, b) {
  const dx = a[0] - b[0];
  const dy = a[1] - b[1];
  const result = dx * dx + dy * dy;
  if (!Number.isSafeInteger(result)) throw new Error("Distance exceeds exact integer range");
  return result;
}

function buildGraph(palette) {
  const allowed = new Set(palette);
  const bound = Math.floor(Math.sqrt(Math.max(...palette)));
  const columns = [];
  for (let x = -bound; x <= bound; x++) {
    for (let y = -bound; y <= bound; y++) {
      if (allowed.has(x * x + y * y)) columns.push([x, y]);
    }
  }
  const positions = new Map();
  for (let index = 0; index < columns.length; index++) {
    const b = columns[index];
    const bit = 1n << BigInt(index);
    for (const difference of columns) {
      const a = [b[0] + difference[0], b[1] + difference[1]];
      const key = a.join(",");
      if (!positions.has(key)) positions.set(key, { point: a, neighbors: 0n, count: 0 });
      const row = positions.get(key);
      if ((row.neighbors & bit) === 0n) {
        row.neighbors |= bit;
        row.count++;
      }
    }
  }
  const origin = positions.get("0,0");
  if (!origin || origin.count !== columns.length) throw new Error("Missing anchor neighborhood");
  return { columns, rows: [...positions.values()], full: origin.neighbors, allowed };
}

function bitCount(mask) {
  let count = 0;
  while (mask !== 0n) {
    mask &= mask - 1n;
    count++;
  }
  return count;
}

function extractWitness(graph, rows, columnMask, target) {
  const A = rows.slice(0, target).map(row => row.point);
  const B = [];
  for (let i = 0; i < graph.columns.length && B.length < target; i++) {
    if (columnMask & (1n << BigInt(i))) B.push(graph.columns[i]);
  }
  if (!A.some(point => point[0] === 0 && point[1] === 0)) {
    if (!rows.some(row => row.point[0] === 0 && row.point[1] === 0)) {
      throw new Error("Anchor does not realize the candidate");
    }
    A[A.length - 1] = [0, 0];
  }
  const used = new Set();
  for (const a of A) for (const b of B) {
    const distance = squaredDistance(a, b);
    if (!graph.allowed.has(distance) || distance === 0) throw new Error("Invalid witness");
    used.add(distance);
  }
  if (A.length !== target || B.length !== target) throw new Error("Unbalanced witness");
  return { A, B, used: [...used].sort((x,y) => x-y) };
}

function decide(graph, target, stateCap) {
  const eligible = graph.rows.filter(row => row.count >= target);
  const queue = [graph.full];
  const seen = new Set(queue);
  let expansions = 0;
  let attempts = 0;
  for (let index = 0; index < queue.length; index++) {
    if (index >= stateCap) return { status: "STATE_CAP", target, expansions, attempts };
    const candidate = queue[index];
    const supports = [];
    const children = new Set();
    expansions++;
    for (const row of eligible) {
      attempts++;
      const intersection = candidate & row.neighbors;
      if (intersection === candidate) {
        supports.push(row);
      } else if (!seen.has(intersection) && !children.has(intersection) &&
                 bitCount(intersection) >= target) {
        children.add(intersection);
      }
    }
    if (supports.length >= target) {
      return { status: "FOUND", target, expansions, attempts,
               ...extractWitness(graph, supports, candidate, target) };
    }
    for (const child of children) {
      seen.add(child);
      queue.push(child);
    }
    if (seen.size > 4 * stateCap) return { status: "STATE_CAP", target, expansions, attempts };
  }
  return { status: "EXHAUSTED_NO_BICLIQUE", target, expansions, attempts };
}

function allSubsetsOfSize(universe, size, visit) {
  const selected = [];
  function extend(start) {
    if (selected.length === size) {
      visit([...selected]);
      return;
    }
    const lastStart = universe.length - (size - selected.length);
    for (let index = start; index <= lastStart; index++) {
      selected.push(universe[index]);
      extend(index + 1);
      selected.pop();
    }
  }
  extend(0);
}

function rationalMatrixRank(matrix) {
  const work = matrix.map(row => row.map(BigInt));
  let rank = 0;
  for (let column = 0; column < work[0].length && rank < work.length; column++) {
    let pivot = rank;
    while (pivot < work.length && work[pivot][column] === 0n) pivot++;
    if (pivot === work.length) continue;
    [work[rank], work[pivot]] = [work[pivot], work[rank]];
    for (let row = rank + 1; row < work.length; row++) {
      const coefficient = work[row][column];
      if (coefficient === 0n) continue;
      const pivotValue = work[rank][column];
      for (let j = column; j < work[row].length; j++) {
        work[row][j] = pivotValue * work[row][j] - coefficient * work[rank][j];
      }
    }
    rank++;
  }
  return rank;
}

function run() {
  const universe = [1,5,9,13,17,25,29,37,41,45,49,53,61,65];
  const scanned = [];
  for (let k = 2; k <= 7; k++) {
    allSubsetsOfSize(universe, k, palette => {
      const graph = buildGraph(palette);
      let decision = decide(graph, 2 * k + 1, 10000);
      if (decision.status === "STATE_CAP") decision = decide(graph, 2 * k + 1, 100000);
      if (decision.status === "STATE_CAP") throw new Error("Unresolved spectrum: " + palette);
      const mask = palette.reduce((bits, value) => bits + 2 ** universe.indexOf(value), 0);
      // Fields specify the universe subset, target, decision, state count, and row tests.
      scanned.push([mask, decision.target, decision.status, decision.expansions, decision.attempts]);
    });
  }
  const examples = [
    [[5],2], [[1,5],4], [[1,5,9],6], [[1,5,9,13],8],
    [[1,5,9,13,17],10], [[1,5,9,13,17,25],12],
    [[1,5,9,13,17,25,29],16], [[1,5,9,13,17,25,29,41],18]
  ];
  const sharpExamples = [];
  for (const [palette, size] of examples) {
    const graph = buildGraph(palette);
    const lower = decide(graph, size, 100000);
    const upper = decide(graph, size + 1, 100000);
    if (lower.status !== "FOUND" || upper.status !== "EXHAUSTED_NO_BICLIQUE") {
      throw new Error("Sharp example failed: " + palette);
    }
    sharpExamples.push({ palette, size, lower, upper });
  }
  const witness = sharpExamples[6].lower;
  const crossMatrix = witness.A.map(a => witness.B.map(b => squaredDistance(a, b)));
  const centered = crossMatrix.map((row,i) => row.map((v,j) =>
    v - crossMatrix[i][0] - crossMatrix[0][j] + crossMatrix[0][0]));
  return {
    status: "COMPLETE_WITHIN_STATED_SPECTRA",
    universe, scanColumns: ["mask","target","decision","expandedIntersections","rowTests"],
    scanned, sharpExamples, crossMatrix,
    crossMatrixRank: rationalMatrixRank(crossMatrix),
    centeredMatrixRank: rationalMatrixRank(centered)
  };
}

if (typeof module !== "undefined" && typeof require !== "undefined" && require.main === module) {
  process.stdout.write(JSON.stringify(run()) + "\n");
}
