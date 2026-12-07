import assert from "node:assert/strict";
import { readFileSync } from "node:fs";

const scalar = JSON.parse(readFileSync(new URL("./word-trees.json", import.meta.url), "utf8"));

function firstHits(period, word, positions, cap) {
  const cells = new Int32Array(cap);
  for (let lane = 0; lane < positions.length; lane++) {
    for (const j of positions[lane]) if (j < cap) cells[j] |= 1 << lane;
  }
  let live = positions.length === 32 ? -1 : (2 ** positions.length - 1) | 0;
  const first = new Int16Array(positions.length);
  first.fill(-1);
  let updates = 0;
  for (let t = 0; t < cap && live !== 0; t++) {
    const on = (word >>> (t % period)) & 1;
    const next = (word >>> ((t + 1) % period)) & 1;
    if (on) {
      let hits = live & (next ? cells[0] : ~cells[0]);
      live &= ~hits;
      while (hits) {
        const lane = 31 - Math.clz32(hits & -hits);
        first[lane] = t;
        hits &= hits - 1;
      }
    }
    let east = -on;
    for (let j = 0; j < cap - t - 1; j++) {
      const center = cells[j];
      cells[j] = cells[j + 1] ^ (center | east);
      east = center;
      updates++;
    }
  }
  assert.equal(live, 0);
  return { first, updates };
}

function verify(periodCase) {
  const { period, maximum, words } = periodCase;
  let total = 0;
  let physical = 0;
  for (const wordCase of words) {
    const { word } = wordCase;
    let frontier = [[]];
    let nodes = 0;
    let simulatedTicks = 0;
    let largest = -1;
    for (let depth = 0; depth <= 4; depth++) {
      const next = [];
      for (let base = 0; base < frontier.length; base += 32) {
        const group = frontier.slice(base, base + 32);
        const result = firstHits(period, word, group, maximum + 1);
        physical += result.updates;
        for (let i = 0; i < group.length; i++) {
          const before = group[i];
          const t = result.first[i];
          largest = Math.max(largest, t);
          nodes++;
          simulatedTicks += t;
          if (depth === 4) continue;
          const low = before.length ? before[before.length - 1] + 1 : 0;
          for (let j = low; j <= t; j++) next.push([...before, j]);
        }
      }
      frontier = next;
    }
    assert.equal(nodes, wordCase.nodes);
    assert.equal(simulatedTicks, wordCase.updates);
    assert.equal(largest, wordCase.worst);
    const sharp = firstHits(period, word, [wordCase.examplePositions], maximum + 1);
    assert.equal(sharp.first[0], wordCase.worst);
    total += nodes;
  }
  return { period, testedWords: words.length, reconstructedTreeNodes: total, physicalCellUpdates: physical };
}

console.log(JSON.stringify(scalar.map(verify), null, 2));
