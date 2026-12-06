/** Check endpoint distances before and after deleting an edge between two degree-four vertices. */
function breadthFirstLayers(adjacency) {
  const layers = [];
  let frontier = 1;
  let visited = frontier;
  while (frontier) {
    const points = [];
    let next = 0;
    for (let v = 0; v < adjacency.length; v++) {
      if (frontier & (1 << v)) {
        points.push(v);
        next |= adjacency[v];
      }
    }
    layers.push(points);
    frontier = next & ~visited;
    visited |= frontier;
  }
  return {layers, visited};
}

function graphAudit(seed, iterations) {
  let state = seed;
  const counts = {};
  let valid = 0;
  let smallestCounterexample = null;
  function draw(limit) {
    state = (Math.imul(state, 1664525) + 1013904223) >>> 0;
    return Math.floor(state * limit / 4294967296);
  }
  for (let trial = 0; trial < iterations; trial++) {
    const n = 8 + 2 * (trial % 7);
    const adjacency = Array(n).fill(0);
    const stubs = [];
    for (let v = 0; v < n; v++) {
      const degree = v < 2 ? 2 : v < 4 ? 4 : 3;
      for (let j = 0; j < degree; j++) stubs.push(v);
    }
    for (let j = stubs.length - 1; j > 0; j--) {
      const target = draw(j + 1);
      [stubs[j], stubs[target]] = [stubs[target], stubs[j]];
    }
    let simple = true;
    for (let j = 0; j < stubs.length; j += 2) {
      const x = stubs[j];
      const y = stubs[j + 1];
      if (x === y || (adjacency[x] & (1 << y))) {
        simple = false;
        break;
      }
      adjacency[x] |= 1 << y;
      adjacency[y] |= 1 << x;
    }
    // Vertices 0 and 1 are the marks. Their neighbors must all have degree three.
    if (!simple || (adjacency[0] & 2) || ((adjacency[0] | adjacency[1]) & 12)) continue;
    if (!(adjacency[2] & 8)) continue;
    const before = breadthFirstLayers(adjacency);
    if (before.visited !== (1 << n) - 1) continue;
    adjacency[2] ^= 8;
    adjacency[3] ^= 4;
    const after = breadthFirstLayers(adjacency);
    adjacency[2] ^= 8;
    adjacency[3] ^= 4;
    const distance = before.layers.findIndex(layer => layer.includes(1));
    const result = after.layers.findIndex(layer => layer.includes(1));
    counts[distance] ??= {checked: 0, changed: 0};
    counts[distance].checked++;
    valid++;
    if (distance === result) continue;
    counts[distance].changed++;
    if (distance <= 4) throw Error("a distance at most four changed");
    if (distance === 5 && (!smallestCounterexample || n < smallestCounterexample.n)) {
      smallestCounterexample = {n, adjacency, before: before.layers, after: after.layers, distance, result};
    }
  }
  return {seed, iterations, valid, counts, smallestCounterexample};
}

const result = graphAudit(0x40264, 1300000);
const shortCases = [2, 3, 4].map(i => result.counts[i].checked);
if (result.valid !== 15943 || String(shortCases) !== "4141,4395,4787" ||
    result.smallestCounterexample.n !== 10 || result.smallestCounterexample.result !== 6) {
  throw Error("the fixed graph replay changed");
}
console.log(JSON.stringify(result, null, 2));
