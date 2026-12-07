import assert from "node:assert/strict";

const existing = [7, 23, 28, 60, 97, 79, 121, 150, 187];

function tick(row, black) {
  return (row >> 1n) ^ (row | ((row << 1n) | BigInt(black)));
}

function firstWitness(seed, word, period) {
  let row = seed;
  for (let t = 0; t < 10000; t++) {
    const on = (word >>> (t % period)) & 1;
    const next = (word >>> ((t + 1) % period)) & 1;
    if (on && Number(row & 1n) === next) return t;
    row = tick(row, on);
  }
  throw new Error("A sparse recursion node failed to exhibit a witness");
}

function wordTree(period, word) {
  let nodes = 0;
  let updates = 0;
  let priorNodes = 0;
  let priorWorst = 0;
  let worst = -1;
  let examplePositions = [];
  function visit(seed, low, positions) {
    const t = firstWitness(seed, word, period);
    nodes++;
    updates += t;
    if (positions.length <= 3) {
      priorNodes++;
      priorWorst = Math.max(priorWorst, t);
    }
    if (t > worst) {
      worst = t;
      examplePositions = positions;
    }
    if (positions.length === 4) return;
    for (let j = low; j <= t; j++) {
      visit(seed | (1n << BigInt(j)), j + 1, [...positions, j]);
    }
  }
  visit(0n, 0, []);
  return { word, nodes, updates, priorNodes, priorWorst, worst, examplePositions };
}

const cases = [];
for (let p = 1; p <= 9; p++) {
  const words = [];
  for (let word = 1; word < 2 ** p; word++) words.push(wordTree(p, word));
  const largest = Math.max(...words.map(w => w.worst));
  const original = Math.max(...words.map(w => w.priorWorst));
  assert.equal(original, existing[p - 1]);
  cases.push({
    period: p,
    priorThreeSiteMaximum: original,
    maximum: largest,
    example: words.find(w => w.worst === largest),
    originalNodes: words.reduce((n, w) => n + w.priorNodes, 0),
    nodes: words.reduce((n, w) => n + w.nodes, 0),
    updates: words.reduce((n, w) => n + w.updates, 0),
    words,
  });
}
console.log(JSON.stringify(cases));
