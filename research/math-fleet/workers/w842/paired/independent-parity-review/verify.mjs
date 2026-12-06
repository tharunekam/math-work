import assert from "node:assert/strict";
import {pathToFileURL} from "node:url";

function auditSixMatching() {
  const edges = [];
  const free = [];
  const color = [];
  for (let a = 0; a < 6; a++) for (let b = a + 1; b < 6; b++) {
    const id = edges.length;
    edges.push([a, b]);
    if ((a >> 1) === (b >> 1)) color[id] = 0;
    else free.push(id);
  }
  const subsets = [];
  for (let s = 0; s < 64; s++) {
    const ids = [];
    for (let i = 0; i < edges.length; i++) {
      const [a, b] = edges[i];
      if ((s & (1 << a)) && (s & (1 << b))) ids.push(i);
    }
    if (ids.length >= 3) subsets.push(ids);
  }
  const pop = new Uint8Array(1 << 14);
  for (let i = 1; i < pop.length; i++) pop[i] = pop[i >> 1] + (i & 1);
  subsets.sort((a,b) => a.length-b.length);
  const counts = Array(16).fill(0);
  let total = 0;
  let survivors = 0;
  function extend(i, largest) {
    if (i < free.length) {
      for (let c = 1; c <= largest + 1; c++) {
        color[free[i]] = c;
        extend(i + 1, Math.max(c, largest));
      }
      return;
    }
    total++;
    for (const ids of subsets) {
      let mask = 0;
      for (const id of ids) mask |= 1 << color[id];
      const deficit = ids.length-pop[mask];
      if (deficit % 2) {
        counts[deficit]++;
        return;
      }
    }
    survivors++;
  }
  extend(0, 0);
  return {total, survivors, firstOddLoss: counts};
}

// A color with no two-colored triangle is an equivalence graph: every
// connected color component is a clique. A monochrome K4 is forbidden.
function candidates(orientation, edge, subsets, population) {
  const equal = [];
  const different = [];
  let bit = 0;
  for (let a = 0; a < 4; a++) for (let b = a + 1; b < 4; b++) {
    const right = (orientation >> bit++) & 1;
    equal.push([edge[2 * a][2 * b + right], edge[2 * a + 1][2 * b + 1 - right]]);
    different.push([edge[2 * a][2 * b + 1 - right], edge[2 * a + 1][2 * b + right]]);
  }
  function effect(blocks) {
    let value = 0n;
    for (let i = 0; i < subsets.length; i++) {
      if (blocks.every(block => population[block & subsets[i]] % 2 === 0)) value |= 1n << BigInt(i);
    }
    return value;
  }
  const choices = [];
  function visit(vertex, blocks, mask) {
    if (vertex === 8) {
      if (!mask || equal.some(([a,b]) => Boolean(mask & a) !== Boolean(mask & b))) return;
      if (different.some(([a,b]) => (mask & a) && (mask & b))) return;
      choices.push({mask, effect: effect(blocks), blockSizes: blocks.map(b => population[b])});
      return;
    }
    const vertexBit = 1 << vertex;
    for (let i = 0; i < blocks.length; i++) {
      const block = blocks[i];
      if (population[block] === 3 || (block & (1 << (vertex ^ 1)))) continue;
      let added = 0;
      for (let j = 0; j < vertex; j++) if (block & (1 << j)) added |= edge[vertex][j];
      blocks[i] |= vertexBit;
      visit(vertex + 1, blocks, mask | added);
      blocks[i] = block;
    }
    blocks.push(vertexBit);
    visit(vertex + 1, blocks, mask);
    blocks.pop();
  }
  visit(0, [], 0);
  return {choices, goal: effect([3, 12, 48, 192])};
}

function inBinarySpan(choices, row) {
  const basis = new Map();
  const leading = value => value.toString(2).length - 1;
  for (const choice of choices) {
    let x = choice.effect | (BigInt(choice.mask) << 100n);
    while (x) {
      const i = leading(x);
      if (!basis.has(i)) {
        basis.set(i, x);
        break;
      }
      x ^= basis.get(i);
    }
  }
  while (row) {
    const pivot = basis.get(leading(row));
    if (!pivot) return false;
    row ^= pivot;
  }
  return true;
}

function auditOrientation(orientation) {
  const edge = Array.from({length: 8}, () => Array(8));
  let index = 0;
  let matched = 0;
  for (let a = 0; a < 8; a++) for (let b = a+1; b < 8; b++) {
    edge[a][b] = edge[b][a] = 2 ** index++;
    if ((a >> 1) === (b >> 1)) matched |= edge[a][b];
  }
  const population = new Uint8Array(256);
  for (let i = 1; i < 256; i++) population[i] = population[i >> 1] + (i & 1);
  const subsets = Array.from({length: 256}, (_, i) => i).filter(i => [4, 6].includes(population[i]));
  const {choices, goal} = candidates(orientation, edge, subsets, population);
  let nodes = 0;
  let linearPrunes = 0;

  function fill(remaining, needed, available) {
    nodes++;
    if (!remaining) return needed === 0n;
    if (!inBinarySpan(available, needed | (BigInt(remaining) << 100n))) {
      linearPrunes++;
      return false;
    }
    let smallest;
    for (let i = 0; i < 28; i++) {
      const bit = 1 << i;
      if (!(remaining & bit)) continue;
      const options = available.filter(record => record.mask & bit);
      if (!smallest || options.length < smallest.length) smallest = options;
    }
    for (const choice of smallest) {
      const next = remaining ^ choice.mask;
      if (fill(next, needed ^ choice.effect, available.filter(other => (other.mask & next) === other.mask))) {
        return true;
      }
    }
    return false;
  }
  const hasEvenColoring = fill(((1 << 28) - 1) ^ matched, goal, choices);
  assert.equal(hasEvenColoring, false);
  return {orientation, choices: choices.length, nodes, linearPrunes};
}

export function verifyParityReview() {
  const six = auditSixMatching();
  assert.equal(six.total, 4213597);
  assert.equal(six.survivors, 0);
  const orientations = Array.from({length: 64}, (_, i) => auditOrientation(i));
  const nodes = orientations.reduce((sum, row) => sum + row.nodes, 0);
  assert.equal(nodes, 5592);
  return {six, nodes, orientations};
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  console.log(JSON.stringify(verifyParityReview(), null, 2));
}
