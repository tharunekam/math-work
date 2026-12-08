import assert from 'node:assert/strict';

function segmentEndpoints(starts, changes) {
  return starts.flatMap((start, i) => [start, start.map((v,j) => v + changes[i][j])]);
}

function audit(sites, squared, expected, count) {
  const classes = new Map();
  for (let i = 0; i < sites.length; ++i) {
    for (let j = i + 1; j < sites.length; ++j) {
      const delta = sites[i].map((v,k) => v - sites[j][k]);
      const key = squared(delta).join(',');
      if (!classes.has(key)) classes.set(key, []);
      classes.get(key).push([i,j]);
    }
  }
  assert.equal(classes.size, count);
  const repeated = Object.fromEntries([...classes].filter(([,pairs]) => pairs.length > 1));
  assert.deepEqual(repeated, expected);
  return repeated;
}

const D = 2216n;
const pin = (x, y) => [x*D,0n,y*D,0n];
const first = segmentEndpoints(
  [pin(0n,0n),pin(100n,17n),pin(1000n,-43n),pin(10000n,263n)],
  [[D,0n,0n,0n],[1551n,7n,-33n,47n],[10n*D,0n,0n,0n],[15510n,-70n,-330n,-470n]]
);
const dyadic = audit(first, ([x,b,y,d]) =>
  [x*x+161n*b*b+7n*(y*y+161n*d*d),2n*x*b+14n*y*d],
  {'4910656,0': [[0,1],[2,3]], '491065600,0': [[4,5],[6,7]]}, 26);
assert.equal(1108n**2n,2216n*554n);
assert.equal(2n*1551n*1108n,2216n*1551n);
assert.equal(1551n**2n-161n*7n**2n,2216n*1082n);

const E = 432n;
const second = segmentEndpoints(
  [[0n,0n,0n],[100n*E,0n,0n],[50n*E,0n,50n*E],[10000n*E,263n*E,0n]],
  [[E,0n,0n],[-189n,81n,0n],[10n*E,0n,0n],[-3040n,640n,0n]]
);
const equilateral = audit(second, ([x,y,z]) => [x*x+23n*y*y+3n*z*z,2n*y*z],
  {'186624,0': [[0,1],[2,3]], '1866240000,0': [[0,2],[0,4],[2,4]], '18662400,0': [[4,5],[6,7]]}, 24);
console.log(JSON.stringify({dyadic,equilateral},null,2));
