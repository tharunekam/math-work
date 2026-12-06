function matchingCardinalityAudit(orders) {
  const phi = (edges, sides) => {
    const quotient = Math.floor(edges / sides), remainder = edges % sides;
    return sides * quotient * (quotient - 1) / 2 + remainder * quotient;
  };
  const maximumOrder = Math.max(...orders);
  const vectors = Object.fromEntries(orders.map(order => [order, Array(Math.floor(order / 2) + 1).fill(0)]));
  const witnesses = Object.fromEntries(orders.map(order => [order, []]));
  const statistics = [];
  for (let labels = 1; labels <= Math.floor(maximumOrder / 2); labels++) {
    const maximumEndpoints = maximumOrder - 2 * labels;
    const budget = labels * (labels - 1) / 2;
    const maximumCells = labels * Math.floor(maximumEndpoints / 2);
    const patterns = [];
    for (let endpoints = 2; endpoints <= maximumEndpoints; endpoints++) {
      const capacity = Math.min(labels, Math.floor(endpoints * endpoints / 4));
      for (let cells = 1; cells <= capacity; cells++) {
        let chosen = null;
        for (let left = 1; left <= Math.floor(endpoints / 2); left++) {
          const right = endpoints - left;
          if (cells > left * right) continue;
          const cost = phi(cells, left) + phi(cells, right);
          if (chosen === null || cost < chosen.cost) chosen = {endpoints, cells, left, right, cost};
        }
        if (chosen !== null && chosen.cost <= budget) patterns.push(chosen);
      }
    }
    const cost = Array.from({length:maximumEndpoints + 1}, () => new Int32Array(maximumCells + 1).fill(budget + 1));
    const predecessor = Array.from({length:maximumEndpoints + 1}, () => Array(maximumCells + 1).fill(null));
    cost[0][0] = 0;
    let transitions = 0, reachable = 0;
    for (let used = 0; used <= maximumEndpoints; used++) {
      for (let cells = 0; cells <= maximumCells; cells++) {
        const previous = cost[used][cells];
        if (previous > budget) continue;
        reachable++;
        for (let index = 0; index < patterns.length; index++) {
          const layer = patterns[index];
          const nextUsed = used + layer.endpoints, nextCells = cells + layer.cells;
          const nextCost = previous + layer.cost;
          if (nextUsed > maximumEndpoints || nextCells > maximumCells || nextCost > budget) continue;
          transitions++;
          if (nextCost < cost[nextUsed][nextCells]) {
            cost[nextUsed][nextCells] = nextCost;
            predecessor[nextUsed][nextCells] = {used, cells, index};
          }
        }
      }
    }
    for (const order of orders) {
      if (2 * labels > order) continue;
      const endpointLimit = order - 2 * labels;
      let bestCells = 0, used = 0;
      for (let endpoints = 0; endpoints <= endpointLimit; endpoints++) {
        for (let cells = bestCells + 1; cells <= maximumCells; cells++) {
          if (cost[endpoints][cells] <= budget) {
            bestCells = cells;
            used = endpoints;
          }
        }
      }
      vectors[order][labels] = bestCells;
      const layers = [];
      let backUsed = used, backCells = bestCells;
      while (backCells > 0) {
        const step = predecessor[backUsed][backCells];
        if (step === null) throw Error("Missing predecessor");
        layers.push({...patterns[step.index]});
        backUsed = step.used;
        backCells = step.cells;
      }
      if (backUsed !== 0) throw Error("Nonempty zero-cardinality predecessor");
      const totalEndpoints = layers.reduce((sum, layer) => sum + layer.endpoints, 0);
      const totalCells = layers.reduce((sum, layer) => sum + layer.cells, 0);
      const totalCost = layers.reduce((sum, layer) => sum + layer.cost, 0);
      if (totalEndpoints > endpointLimit || totalCells !== bestCells || totalCost > budget) throw Error("Invalid reconstructed profile");
      for (const layer of layers) {
        if (!(layer.left >= 1 && layer.right >= 1 && layer.cells >= 1 &&
              layer.cells <= labels && layer.cells <= layer.left * layer.right &&
              layer.endpoints === layer.left + layer.right &&
              layer.cost === phi(layer.cells, layer.left) + phi(layer.cells, layer.right))) throw Error("Invalid layer");
      }
      witnesses[order].push({labels, endpointLimit, collisionBudget:budget, cells:bestCells,
        endpoints:totalEndpoints, collisionCost:totalCost, layers});
    }
    statistics.push({labels, patterns:patterns.length, reachable, transitions});
  }
  const maxima = Object.fromEntries(orders.map(order => [order, Math.max(...vectors[order])]));
  return {orders, vectors, maxima, witnesses, statistics};
}

function replayProfiles(result) {
  let profileCount = 0;
  let layerCount = 0;
  for (const order of result.orders) {
    for (const profile of result.witnesses[order]) {
      let endpoints = 0;
      let cells = 0;
      let collisionCost = 0;
      for (const layer of profile.layers) {
        for (const value of [layer.left, layer.right, layer.cells]) {
          if (!Number.isSafeInteger(value) || value < 1) throw Error("Invalid positive integer");
        }
        if (layer.cells > profile.labels || layer.cells > layer.left * layer.right) throw Error("Layer capacity");
        let counted = 0;
        for (let edge = 0; edge < layer.cells; edge++) {
          counted += Math.floor(edge / layer.left) + Math.floor(edge / layer.right);
        }
        if (counted !== layer.cost) throw Error("Independent collision replay");
        endpoints += layer.left + layer.right;
        cells += layer.cells;
        collisionCost += counted;
        layerCount++;
      }
      let pairs = 0;
      for (let label = 0; label < profile.labels; label++) pairs += label;
      if (endpoints + 2 * profile.labels > order || collisionCost > pairs ||
          cells !== result.vectors[order][profile.labels] ||
          endpoints !== profile.endpoints || collisionCost !== profile.collisionCost) {
        throw Error("Independent profile replay");
      }
      profileCount++;
    }
  }
  return {profileCount, layerCount};
}

const expectedVectors = {
  "36": [
    0,
    17,
    16,
    16,
    17,
    18,
    19,
    21,
    22,
    22,
    22,
    22,
    18,
    14,
    14,
    9,
    4,
    1,
    0
  ],
  "38": [
    0,
    18,
    17,
    17,
    18,
    19,
    20,
    22,
    23,
    24,
    24,
    23,
    24,
    18,
    15,
    15,
    9,
    4,
    1,
    0
  ],
  "40": [
    0,
    19,
    18,
    18,
    19,
    20,
    21,
    23,
    25,
    25,
    26,
    27,
    25,
    24,
    18,
    16,
    16,
    9,
    4,
    1,
    0
  ],
  "42": [
    0,
    20,
    19,
    19,
    20,
    21,
    22,
    24,
    26,
    27,
    27,
    28,
    28,
    26,
    24,
    19,
    17,
    16,
    9,
    4,
    1,
    0
  ],
  "44": [
    0,
    21,
    20,
    20,
    21,
    22,
    23,
    25,
    28,
    28,
    29,
    30,
    30,
    28,
    28,
    24,
    20,
    17,
    16,
    9,
    4,
    1,
    0
  ],
  "46": [
    0,
    22,
    21,
    21,
    22,
    23,
    24,
    26,
    29,
    30,
    30,
    31,
    33,
    33,
    29,
    30,
    25,
    20,
    18,
    16,
    9,
    4,
    1,
    0
  ],
  "48": [
    0,
    23,
    22,
    22,
    23,
    24,
    25,
    27,
    30,
    31,
    32,
    33,
    34,
    35,
    33,
    31,
    32,
    25,
    20,
    19,
    16,
    9,
    4,
    1,
    0
  ],
  "50": [
    0,
    24,
    23,
    23,
    24,
    25,
    26,
    28,
    31,
    33,
    33,
    34,
    36,
    37,
    37,
    34,
    33,
    32,
    25,
    21,
    20,
    16,
    9,
    4,
    1,
    0
  ]
};
const orders = Object.keys(expectedVectors).map(Number);
const result = matchingCardinalityAudit(orders);
for (const order of orders) {
  if (JSON.stringify(result.vectors[order]) !== JSON.stringify(expectedVectors[order])) {
    throw Error("Reference vector mismatch at order " + order);
  }
}
result.verification = {
  ...replayProfiles(result),
  checkedVectorEntries: Object.values(result.vectors).reduce((count, row) => count + row.length, 0),
  feasibleTransitions: result.statistics.reduce((count, row) => count + row.transitions, 0),
  referenceVectorsMatch: true
};
console.log(JSON.stringify(result, null, 2));
export { matchingCardinalityAudit, replayProfiles };
