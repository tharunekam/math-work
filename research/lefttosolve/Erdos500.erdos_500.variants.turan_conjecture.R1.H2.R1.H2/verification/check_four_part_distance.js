// Exact basis in the Hamming cube consists of all uniform clean 3-graphs.
// Vertex sets use at most six vertices, so every mask fits in a 32-bit word.
function popcount(value) {
  let count = 0;
  while (value) {
    value &= value - 1;
    count++;
  }
  return count;
}

function checkOrder(n) {
  const triples = [], quartets = [];
  for (let set = 0; set < 2 ** n; set++) {
    if (popcount(set) === 3) triples.push(set);
    if (popcount(set) === 4) quartets.push(set);
  }
  const faces = quartets.map(set => triples.reduce((mask, t, i) =>
    (set & t) === t ? mask | (1 << i) : mask, 0));
  const graphCount = 2 ** triples.length;
  const dist = new Uint8Array(graphCount).fill(255);
  const badOne = new Uint8Array(graphCount);
  const badFull = new Uint8Array(graphCount);
  const cleanGraphs = [];
  for (let graph = 0; graph < graphCount; graph++) {
    for (const faceMask of faces) {
      const induced = popcount(graph & faceMask);
      if (induced === 1) badOne[graph]++;
      if (induced === 4) badFull[graph]++;
    }
    if (badOne[graph] + badFull[graph] === 0) {
      dist[graph] = 0;
      cleanGraphs.push(graph);
    }
  }

  // After coordinate j, the minimum includes all clean targets obtained by
  // editing any subset of the first j coordinates. Both directions cost one.
  for (let step = 1; step < graphCount; step *= 2) {
    for (let block = 0; block < graphCount; block += 2 * step) {
      for (let lo = block; lo < block + step; lo++) {
        const hi = lo + step, a = dist[lo], b = dist[hi];
        dist[lo] = Math.min(a, b + 1);
        dist[hi] = Math.min(b, a + 1);
      }
    }
  }

  // Independently verify the computed distances by the shortest path equations.
  // Each positive value has a neighbor one level below; every adjacent pair
  // differs by at most one. Together with the exact zero set this is sufficient.
  let farthest = 0;
  for (let graph = 0; graph < graphCount; graph++) {
    const empty = dist[graph] === 0;
    if (empty !== (badOne[graph] + badFull[graph] === 0)) throw Error("zero set");
    let descends = empty;
    for (let i = 0; i < triples.length; i++) {
      const neighbor = dist[graph ^ (1 << i)];
      if (Math.abs(dist[graph] - neighbor) > 1) throw Error("Lipschitz");
      if (neighbor + 1 === dist[graph]) descends = true;
    }
    if (!descends) throw Error("no descent");
    farthest = Math.max(farthest, dist[graph]);
  }

  const cleanCount = cleanGraphs.length;
  const closest = new Map();
  function optimalTargets(graph) {
    if (!closest.has(graph)) {
      closest.set(graph, cleanGraphs.filter(target => popcount(graph ^ target) === dist[graph]));
    }
    return closest.get(graph);
  }

  let checks = 0, positiveClassChecks = 0, optimalTargetCount = 0, tieCases = 0;
  const observed = new Set();
  for (let map = 0; map < 4 ** n; map++) {
    const color = Array.from({length: n}, (_, i) => (map >> (2 * i)) & 3);
    const sizes = [0, 0, 0, 0];
    for (const c of color) sizes[c]++;
    const [a, b, c, d] = [...sizes].sort((u, v) => u - v);
    const faceMasks = [0, 0, 0, 0];
    for (const [i, triple] of triples.entries()) {
      let used = 0;
      for (let v = 0; v < n; v++) if (triple & (1 << v)) used |= 1 << color[v];
      if (popcount(used) === 3) faceMasks[Math.log2(15 ^ used)] |= 1 << i;
    }
    for (let template = 0; template < 16; template++) {
      let graph = 0;
      for (let i = 0; i < 4; i++) if (template & (1 << i)) graph |= faceMasks[i];
      const count = popcount(template);
      const predicted = count === 1 || count === 4 ? a * b * c : 0;
      if (dist[graph] !== predicted ||
          badOne[graph] !== (count === 1 ? a*b*c*d : 0) ||
          badFull[graph] !== (count === 4 ? a*b*c*d : 0)) {
        throw Error(JSON.stringify({n, color, sizes, template, graph, predicted}));
      }
      const predictedTargets = new Set();
      if (predicted === 0) {
        predictedTargets.add(graph);
      } else {
        for (let i = 0; i < 4; i++) {
          if (sizes[i] === d) predictedTargets.add(graph ^ faceMasks[i]);
        }
      }
      const actualTargets = optimalTargets(graph);
      if (actualTargets.length !== predictedTargets.size ||
          actualTargets.some(target => !predictedTargets.has(target))) {
        throw Error("optimal targets differ for " + JSON.stringify({n, color, template}));
      }
      optimalTargetCount += actualTargets.length;
      if (actualTargets.length > 1) tieCases++;
      if (a > 0) positiveClassChecks++;
      observed.add(graph);
      checks++;
    }
  }
  return {n, graphCount, cleanCount, farthest, maps: 4 ** n, templates: 16,
    pullbacksChecked: checks, positiveClassChecks, distinctPullbacks: observed.size, optimalTargetCount, tieCases};
}

function checkEnvelopes(maxOrder) {
  let sizeProfiles = 0, occupiedProfiles = 0, lowerEqualities = 0, upperEqualities = 0;
  for (let ia = 0; 4 * ia <= maxOrder; ia++) {
    for (let ib = ia; ia + 3 * ib <= maxOrder; ib++) {
      for (let ic = ib; ia + ib + 2 * ic <= maxOrder; ic++) {
        for (let id = ic; ia + ib + ic + id <= maxOrder; id++) {
          const [a, b, c, d] = [ia, ib, ic, id].map(BigInt);
          const n = a + b + c + d, edits = a*b*c, quartets = edits*d;
          const lower = edits**4n - (edits*n - 3n*quartets)*quartets**2n;
          const upper = (edits*n - quartets)**3n - 27n*edits**4n;
          const x = b-a, y = c-b;
          const lowerFactors = edits**3n*((d-a)*(d-b)*c + d*(d-c)*((d-a)+(d-b)));
          const upperFactors = edits**3n*(9n*a*(x*x+x*y+y*y) + (2n*x+y)**3n);
          if (lower < 0n || upper < 0n || lower !== lowerFactors || upper !== upperFactors)
            throw Error("invalid envelope at class sizes " + [a,b,c,d].join(","));
          sizeProfiles++;
          if (ia === 0) continue;
          occupiedProfiles++;
          if ((lower === 0n) !== (ib === id) || (upper === 0n) !== (ia === ic))
            throw Error("unexpected equality at class sizes " + [a,b,c,d].join(","));
          if (lower === 0n) lowerEqualities++;
          if (upper === 0n) upperEqualities++;
        }
      }
    }
  }
  return {maxOrder, sizeProfiles, occupiedProfiles, lowerEqualities, upperEqualities};
}

const rows = Array.from({length: 7}, (_, n) => checkOrder(n));
const report = {schema: 3, rows, countBounds: checkEnvelopes(100),
  totalGraphsInDistanceTransforms: rows.reduce((s, r) => s + r.graphCount, 0),
  totalPullbacksChecked: rows.reduce((s, r) => s + r.pullbacksChecked, 0),
  totalOptimalTargets: rows.reduce((s, r) => s + r.optimalTargetCount, 0),
  totalTieCases: rows.reduce((s, r) => s + r.tieCases, 0),
  totalNonemptyFiberPullbacks: rows.reduce((s, r) => s + r.positiveClassChecks, 0)};
console.log(JSON.stringify(report, null, 2));
