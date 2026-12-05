import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';

function countExtensions(points) {
  const order = 2187;
  const add = new Int16Array(order * order);
  const negative = new Int16Array(order);
  for (let x = 0; x < order; x++) {
    for (let y = 0; y < order; y++) {
      const high = Math.floor(x / 3) * order + Math.floor(y / 3);
      add[x * order + y] = 3 * add[high] + (x + y) % 3;
    }
    negative[x] = add[x * order + x];
  }

  const axis = new Int16Array(order * order);
  for (let x = 1; x < order; x++) for (let y = 0; y < x; y++) {
    const difference = add[x * order + negative[y]];
    axis[x * order + y] = axis[y * order + x] = Math.min(difference, negative[difference]);
  }
  const counts = new Uint8Array(order);
  for (let i = 1; i < points.length; i++) for (let j = 0; j < i; j++) {
    counts[axis[order * points[i] + points[j]]]++;
  }
  const deficits = [];
  const bit = new Uint16Array(order);
  for (let d = 1; d < order; d++) if (counts[d] === 2) {
    bit[d] = 1 << deficits.length;
    deficits.push(d);
  }
  if (points.length !== 23 || new Set(points).size !== 23 || deficits.length !== 13) {
    throw new Error('Expected the 23-point configuration with thirteen deficits');
  }
  const full = (1 << deficits.length) - 1;
  const candidates = [];
  for (let y = 0; y < order; y++) if (!points.includes(y)) {
    let mask = 0;
    for (const x of points) mask |= bit[axis[y * order + x]];
    let weight = 0;
    for (let remaining = mask; remaining; remaining &= remaining - 1) weight++;
    candidates.push({y, mask, weight});
  }
  candidates.sort((a, b) => b.weight - a.weight || a.y - b.y);
  const n = candidates.length;
  const masks = Int16Array.from(candidates, c => c.mask);
  const weights = Int8Array.from(candidates, c => c.weight);
  const pairs = new Uint16Array(n * n);
  for (let i = 1; i < n; i++) for (let j = 0; j < i; j++) {
    pairs[i*n+j] = bit[axis[candidates[i].y*order+candidates[j].y]];
  }
  let tested = 0;
  let covered = 0;
  for (let a = 0; a < n-3 && 4*weights[a]+6 >= 13; a++) {
    for (let b = a+1; b < n-2 && weights[a]+3*weights[b]+6 >= 13; b++) {
      const firstTwo = masks[a] | masks[b] | pairs[b*n+a];
      for (let c = b+1; c < n-1 && weights[a]+weights[b]+2*weights[c]+6 >= 13; c++) {
        const firstThree = firstTwo | masks[c] | pairs[c*n+a] | pairs[c*n+b];
        for (let d = c+1; d < n && weights[a]+weights[b]+weights[c]+weights[d]+6 >= 13; d++) {
          tested++;
          const mask = firstThree | masks[d] | pairs[d*n+a] | pairs[d*n+b] | pairs[d*n+c];
          if (mask === full) covered++;
        }
      }
    }
  }
  const universe = n * (n-1) * (n-2) * (n-3) / 24;
  return {deficits, universe, pruned: universe-tested, tested, covered};
}

const source = JSON.parse(readFileSync(process.argv[2], 'utf8'));
const result = countExtensions(source.assumed_points);
assert.deepEqual(result.deficits, source.deficit_directions);
assert.equal(result.universe, source.all_four_subsets);
assert.equal(result.pruned, source.score_bound_exclusions);
assert.equal(result.tested, source.subsets_tested);
assert.equal(result.covered, source.cover_all_deficits);
console.log(JSON.stringify(result));
