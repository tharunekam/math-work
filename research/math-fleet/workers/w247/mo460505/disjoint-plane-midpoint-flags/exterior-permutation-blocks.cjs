'use strict';
const assert = require('node:assert/strict');
const {models} = require('./pasch-cone-fillings.cjs');
const points = Array.from({length: 13}, (_, i) => i);

function pencil(model, line) {
  const exterior = points.filter(x => !line.includes(x));
  const letters = line.map(p => exterior.map(x => exterior.indexOf(model.op[p][x])));

  // A bipartition of a transitive pencil gives each of its three generators
  // a single bit telling whether it swaps the two classes. Fix the initial bit.
  const twoPointQuotients = [];
  for (let mask = 1; mask < 8; mask++) {
    const color = Array(10).fill(-1);
    color[0] = 0;
    const queue = [0];
    let consistent = true;
    for (let i = 0; i < queue.length; i++) {
      for (let j = 0; j < 3; j++) {
        const next = letters[j][queue[i]];
        const value = color[queue[i]] ^ ((mask >> j) & 1);
        if (color[next] === -1) {
          color[next] = value;
          queue.push(next);
        } else if (color[next] !== value) {
          consistent = false;
        }
      }
    }
    assert.equal(queue.length, 10);
    if (consistent) twoPointQuotients.push(mask);
  }
  assert.equal(twoPointQuotients.length, 0);

  // A five-point quotient pairs the ten vertices. Its partner map commutes
  // with each colored edge and is determined by the partner of vertex zero.
  const fivePointQuotients = [];
  for (let partner = 1; partner < 10; partner++) {
    const mate = Array(10).fill(-1);
    mate[0] = partner;
    const queue = [0];
    let consistent = true;
    for (let i = 0; i < queue.length; i++) {
      const x = queue[i];
      for (const generator of letters) {
        const next = generator[x];
        const value = generator[mate[x]];
        if (mate[next] === -1) {
          mate[next] = value;
          queue.push(next);
        } else if (mate[next] !== value) {
          consistent = false;
        }
      }
    }
    if (!consistent || mate.some((v,x) => v === x || mate[v] !== x)) continue;
    const representatives = mate.map((_, i) => i).filter(i => i < mate[i]);
    const induced = letters.map(g => representatives.map(x =>
      representatives.indexOf(Math.min(g[x], mate[g[x]]))));
    distinctImages(induced);
    const fixed = induced.map(g => g.filter((value, x) => value === x).length).sort();
    fivePointQuotients.push(fixed.join(''));
  }
  assert.ok(fivePointQuotients.length <= 1);
  distinctImages(letters);
  return fivePointQuotients[0] || 'none';
}

function distinctImages(letters) {
  for (let x = 0; x < letters[0].length; x++) {
    assert.equal(new Set(letters.map(g => g[x])).size, 3);
  }
}

function modelProfile(model) {
  const closedSizes = new Set();
  for (let mask = 0; mask < (1 << 13); mask++) {
    const set = points.filter(x => (mask >> x) & 1);
    if (set.every(a => set.every(b => a === b || ((mask >> model.op[a][b]) & 1)))) closedSizes.add(set.length);
  }
  assert.deepEqual([...closedSizes].sort((a,b) => a-b), [0,1,3,13]);
  const flags = {};
  for (const line of model.lines) {
    const kind = pencil(model, line);
    flags[kind] = (flags[kind] || 0) + 1;
  }
  return flags;
}

const profiles = models.map(modelProfile);
assert.deepEqual(profiles, [{none:26}, {none:20,111:3,113:3}]);
const blockSizes = [];
for (let size = 2; size < 120; size++) {
  if (120 % size) continue;
  const degree = 120 / size;
  if (degree < 11 || 26*(degree % 5) > degree) continue;
  blockSizes.push(size);
}
assert.deepEqual(blockSizes, [2,3,4,6,8]);
const admissibleFlags = Array.from({length:14}, (_, marked) => {
  const selected = Array.from({length:13}, (_, i) => i < marked);
  const eligible = selected.filter(flag => [4,12].includes(marked - Number(flag))).length;
  assert.ok(4*eligible <= 9*marked);
  return {marked,eligible};
}).filter(x => x.eligible);
console.log(JSON.stringify({profiles,blockSizes,admissibleFlags,
  maximumPlanesWithOctupleBlocks:Math.floor(27*1463/80)}, null, 2));
