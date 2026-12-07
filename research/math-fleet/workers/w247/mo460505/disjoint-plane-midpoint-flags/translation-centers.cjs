'use strict';

const assert = require('node:assert/strict');
const { models } = require('./pasch-cone-fillings.cjs');
const universe = Array.from({ length: 13 }, (_, i) => i);

function inspectModel(model) {
  const largestStabilizer = {};
  const smallestMissingMaximum = {};
  const capProducts = { 4: new Set(), 6: new Set() };
  let threeCenterSubsets = 0;
  for (let mask = 1; mask < 8191; mask++) {
    const inside = universe.filter(i => mask & (1 << i));
    const outside = universe.filter(i => !(mask & (1 << i)));
    const h = inside.length;
    const maximum = Math.max(...inside.map(p =>
      inside.filter(q => q !== p && outside.includes(model.op[p][q])).length));
    smallestMissingMaximum[h] = Math.min(smallestMissingMaximum[h] ?? 13, maximum);
    if (h % 2) continue;

    const centers = outside.filter(p => inside.every(q => inside.includes(model.op[p][q])));
    largestStabilizer[h] = Math.max(largestStabilizer[h] ?? 0, centers.length);
    if (centers.length >= 3) {
      assert.equal(centers.length, 3);
      assert.equal(h, 10);
      assert.equal(model.op[centers[0]][centers[1]], centers[2]);
      threeCenterSubsets++;
    }
    if (!(h in capProducts) || model.lines.some(line => line.every(p => inside.includes(p)))) continue;
    const multiplicity = new Map();
    for (let i = 0; i < h; i++) for (let j = 0; j < i; j++) {
      const p = model.op[inside[i]][inside[j]];
      multiplicity.set(p, (multiplicity.get(p) ?? 0) + 1);
    }
    capProducts[h].add([...multiplicity.values()].sort().join(''));
  }
  assert.deepEqual(largestStabilizer, { 2: 1, 4: 2, 6: 2, 8: 1, 10: 3, 12: 1 });
  assert.equal(threeCenterSubsets, 26);
  assert.equal(smallestMissingMaximum[9], 4);
  assert.ok([...capProducts[4]].every(key => key.length >= 4));
  assert.ok([...capProducts[6]].every(key => ['1222233', '2222223'].includes(key)));

  let hexagons = 0;
  for (const line of model.lines) {
    const exterior = universe.filter(p => !line.includes(p));
    let bipartite = true;
    const color = new Map([[exterior[0], 0]]);
    const queue = [exterior[0]];
    for (let i = 0; i < queue.length; i++) for (const a of line) {
      const q = model.op[a][queue[i]];
      if (!color.has(q)) {
        color.set(q, 1 - color.get(queue[i]));
        queue.push(q);
      } else if (color.get(q) === color.get(queue[i])) bipartite = false;
    }
    assert.equal(color.size, 10);
    assert.equal(bipartite, false);
    for (let mask = 1; mask < 1023; mask++) {
      const part = new Set(exterior.filter((_, i) => mask & (1 << i)));
      let boundary = 0;
      for (const p of part) for (const a of line) if (!part.has(model.op[a][p])) boundary++;
      assert.ok(boundary >= 3);
    }
    for (let i = 0; i < 3; i++) {
      const a = line[i], b = line[(i + 1) % 3];
      const remaining = new Set(exterior), lengths = [];
      while (remaining.size) {
        const start = remaining.values().next().value;
        let p = start, step = 0;
        do {
          remaining.delete(p);
          p = model.op[step % 2 ? b : a][p];
          step++;
        } while (p !== start);
        lengths.push(step);
        if (step === 6) hexagons++;
      }
      assert.ok(['4,6', '10'].includes(lengths.sort((x, y) => x - y).join(',')));
    }
  }
  assert.ok(hexagons > 0);
  return { largestStabilizer, threeCenterSubsets, hexagons };
}

function verify() {
  return models.map(inspectModel);
}
if (require.main === module) console.log(JSON.stringify(verify(), null, 2));
module.exports = { verify };
