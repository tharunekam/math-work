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

    const pairCases = [];
    for (let a = 0; a < n; a++) for (let b = a+1; b < n; b++) {
      if (adjacency[a].has(b)) {
        pairCases.push({a,b,kind:'diameter'});
        continue;
      }
      const shared = [...adjacency[a]].filter(v => adjacency[b].has(v));
      if (shared.length > 1) throw Error('diameter four-cycle');
      if (!shared.length) {
        const v = [...adjacency[a]][0];
        const w = [...adjacency[b]][0];
        if (new Set([a,b,v,w]).size !== 4 ||
            adjacency[a].has(w) || adjacency[b].has(v)) {
          throw Error('invalid opposite matching');
        }
        pairCases.push({a,b,v,w,kind:'ptolemy'});
        continue;
      }
      const v = shared[0];
      let witness = null;
      for (const [first,second] of [[a,b],[b,a]]) {
        for (const w of adjacency[first]) {
          if (new Set([first,second,v,w]).size === 4 &&
              !adjacency[second].has(w) && !adjacency[v].has(w)) {
            witness = {a:first,b:second,v,w,kind:'three-diameters'};
          }
        }
      }
      if (!witness) throw Error('shared mate has no third diameter witness');
      pairCases.push(witness);
    }
    const inducedPairs = [];
    for (let first = 0; first < edges.length; first++) {
      for (let second = first+1; second < edges.length; second++) {
        const [a,b] = edges[first];
        const [v,w] = edges[second];
        if (new Set([a,b,v,w]).size === 4 &&
            ![a,b].some(x => [v,w].some(y => adjacency[x].has(y)))) {
          inducedPairs.push([edges[first],edges[second]]);
        }
      }
    }
    if (!inducedPairs.length || pairCases.length !== n*(n-1)/2) {
      throw Error('incomplete all-pairs separation');
    }
    diagrams.push({n,id,witnesses,exceptions,inducedPair:inducedPairs[0],pairCases});
  }
  return {integerArithmetic: true, physical, diagrams};
}
module.exports = {run};
if (require.main === module) console.log(JSON.stringify(run()));
