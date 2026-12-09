'use strict';
const {graphOrbits} = require('./diameter-blocks.cjs');

function circlePoints(radius) {
  const result = [];
  for (let x = -radius; x <= radius; x++) {
    const square = radius ** 2 - x ** 2;
    const y = Math.floor(Math.sqrt(square));
    if (y * y !== square) continue;
    result.push([x, y]);
    if (y) result.push([x, -y]);
  }
  return result;
}

function run() {
  const physical = [];
  for (const diameter of [5, 13, 25, 65, 85, 125]) {
    const points = circlePoints(diameter);
    let fixtures = 0;
    let leastMargin = Infinity;
    for (const [bx, by] of points) {
      const x = diameter + bx;
      const y = by;
      const squaredOldPair = x * x + y * y;
      for (const [p, q] of points) {
        const shortSquared = Math.max((p-diameter) ** 2 + q*q, (x-p) ** 2 + (y-q) ** 2);
        for (let penultimate = 1; penultimate < diameter; penultimate++) {
          if (penultimate ** 2 < shortSquared) continue;
          const delta = diameter ** 2 - penultimate ** 2;
          const lowerMargin = squaredOldPair * penultimate ** 2 *
            (4 * diameter ** 2 - penultimate ** 2) - diameter ** 2 * delta ** 2;
          const separationMargin = 3 * squaredOldPair - 4 * (diameter-penultimate) ** 2;
          if (![lowerMargin, separationMargin].every(Number.isSafeInteger)) {
            throw Error('physical fixture exceeds exact integer arithmetic');
          }
          if (lowerMargin < 0 || separationMargin <= 0) throw Error('separation fixture failed');
          fixtures++;
          leastMargin = Math.min(leastMargin, separationMargin);
        }
      }
    }
    if (!fixtures) throw Error('empty diameter fixture');
    physical.push({diameter, fixtures, leastMargin});
  }
  const diagrams = [];
  for (const [n, id] of [[10, 194], [10, 198], [11, 0]]) {
    const edges = n === 11
      ? Array.from({length: 11}, (_,a) => [a, (a+5)%11])
      : graphOrbits(10,9,11)[id];
    const adjacency = Array.from({length:n}, () => new Set());
    for (const [a,b] of edges) { adjacency[a].add(b); adjacency[b].add(a); }
    const witnesses = [];
    const exceptions = [];
    for (let start = 0; start < n; start++) {
      const end = (start+1)%n;
      let witness = null;
      for (const [a,b] of [[start,end],[end,start]]) {
        for (const v of adjacency[a]) for (const w of adjacency[a]) {
          if (new Set([a,b,v,w]).size !== 4) continue;
          if (adjacency[b].has(v) && !adjacency[b].has(w) && !adjacency[v].has(w)) {
            witness = {a,b,v,w};
          }
        }
      }
      if (witness) witnesses.push(witness);
      else exceptions.push([start,end]);
    }
    const expected = id === 194 ? [[0,1],[5,6]] : [];
    if (JSON.stringify(exceptions) !== JSON.stringify(expected)) throw Error('unexpected old boundary exception');
    diagrams.push({n,id,witnesses,exceptions});
  }
  return {integerArithmetic: true, physical, diagrams};
}
module.exports = {run};
if (require.main === module) console.log(JSON.stringify(run()));
