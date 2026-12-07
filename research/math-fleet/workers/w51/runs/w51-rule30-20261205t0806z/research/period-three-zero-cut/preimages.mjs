import assert from "node:assert/strict";
import { readFileSync } from "node:fs";

// For a fixed first predecessor bit, Rule 30 determines the entire row
// from low to high. Once the target has ended, a surviving black bit
// stays black forever and precludes a finite predecessor.
function predecessors(target) {
  const rows = [];
  const stop = target.toString(2).length + 2;
  for (const initial of [false, true]) {
    let east = false;
    let center = initial;
    let row = 0n;
    for (let j = 0; j < stop; j++) {
      if (center) row |= 1n << BigInt(j);
      const observed = Boolean(target & (1n << BigInt(j)));
      const west = observed !== (center || east);
      east = center;
      center = west;
    }
    if (!center && !east) {
      assert.equal((row >> 1n) ^ (row | (row << 1n)), target);
      rows.push(row.toString());
    }
  }
  return rows;
}

function physical(seed, word) {
  let row = seed.toString(2).split("").reverse().map(digit => digit === "1");
  for (let t = 0; t <= 100; t++) {
    const on = Boolean(word & (1 << (t % 3)));
    const after = Boolean(word & (1 << ((t + 1) % 3)));
    if (on && row[0] === after) return t;
    const next = new Array(row.length + 1);
    for (let j = 0; j < next.length; j++) {
      next[j] = Boolean(row[j + 1]) !== (Boolean(row[j]) || (j === 0 ? on : Boolean(row[j - 1])));
    }
    row = next;
  }
  throw new Error("An extremizer exceeded its declared horizon");
}

function responseCode(seed) {
  function step(x) { return (x >> 1n) ^ (x | (2n * x)); }
  let code = 0;
  let row = seed;
  for (let j = 0; j < 20; j++) {
    const residue = Number(row & 7n);
    if (residue !== 1 && residue !== 4) throw new Error("Invalid response prefix");
    if (residue === 1) code += 2 ** j;
    row = step(step(step(row)));
  }
  return code;
}

const records = JSON.parse(readFileSync(new URL("./late-rows.json", import.meta.url)));
assert.equal(records.length,36);
assert.equal(new Set(records.map(r => r.code)).size,36);
for (const row of records) {
  assert(BigInt(row.seed) >= (1n << 58n));
  assert.equal(4n * BigInt(row.seed), BigInt(row.target));
  assert.equal(responseCode(BigInt(row.seed)),row.code);
  assert.equal(physical(BigInt(row.target),3),row.aligned_first_hit);
  assert.deepEqual(predecessors(BigInt(row.target)), row.one_white_predecessors);
  assert.deepEqual(row.one_white_predecessors, []);
}
const rotations = JSON.parse(readFileSync(new URL("./rotations.json", import.meta.url)));
for (const rotation of rotations) {
  for (const row of rotation.extrema) assert.equal(physical(BigInt(row.seed), rotation.word), rotation.maximum);
}
console.log(JSON.stringify({rows: records.length, finitePredecessors: 0, rotatedExtremizers: rotations.reduce((sum, x) => sum + x.extrema.length, 0)}));
