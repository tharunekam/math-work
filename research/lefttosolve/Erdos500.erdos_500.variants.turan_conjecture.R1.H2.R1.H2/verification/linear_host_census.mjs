// Run: node linear_host_census.mjs > linear_host_census.json
// A bit represents an unordered triple of distinct, labeled vertices.

function check(condition, message) {
  if (!condition) {
    throw new Error(message);
  }
}

function subsetsOfSize(vertexCount, size, prefix = [], nextVertex = 0) {
  if (prefix.length === size) {
    return [prefix];
  }

  const subsets = [];
  for (let vertex = nextVertex; vertex < vertexCount; vertex++) {
    const extensions = subsetsOfSize(vertexCount, size, [...prefix, vertex], vertex + 1);
    subsets.push(...extensions);
  }
  return subsets;
}

function permutations(items) {
  if (items.length === 0) {
    return [[]];
  }

  const result = [];
  for (const first of items) {
    const remaining = items.filter(item => item !== first);
    for (const tail of permutations(remaining)) {
      result.push([first, ...tail]);
    }
  }
  return result;
}

// Each host in the orbit has one associated nonempty tripartite target.
// Compare this explicit association to all nearest clean targets found below.
function sixVertexParityOrbit(triples) {
  const host = ["024", "035", "125", "134"];
  const target = ["024", "025", "034", "035", "124", "125", "134", "135"];
  const tripleLabels = triples.map(triple => triple.join(""));
  const allVertices = [0, 1, 2, 3, 4, 5];

  function relabeledMask(edgeLabels, permutation) {
    let mask = 0;
    for (const edge of edgeLabels) {
      const vertices = Array.from(edge, digit => permutation[Number(digit)]);
      vertices.sort((left, right) => left - right);
      const index = tripleLabels.indexOf(vertices.join(""));
      check(index >= 0, "invalid relabeled triple");
      mask |= 1 << index;
    }
    return mask;
  }

  const baseHost = relabeledMask(host, allVertices);
  const partnerByHost = new Map();
  const distinctTargets = new Set();
  let stabilizerSize = 0;
  for (const permutation of permutations(allVertices)) {
    const hostMask = relabeledMask(host, permutation);
    const targetMask = relabeledMask(target, permutation);
    if (partnerByHost.has(hostMask)) {
      check(partnerByHost.get(hostMask) === targetMask, "nonempty orbit target not well-defined");
    }
    partnerByHost.set(hostMask, targetMask);
    distinctTargets.add(targetMask);
    if (hostMask === baseHost) {
      stabilizerSize++;
    }
  }

  return {
    partnerByHost,
    report: {
      host,
      nonempty_target: target,
      labeled_hosts: partnerByHost.size,
      stabilizer: stabilizerSize,
      distinct_nonempty_targets: distinctTargets.size,
    },
  };
}

function census(vertexCount) {
  const triples = subsetsOfSize(vertexCount, 3);
  const tripleCount = triples.length;
  const graphCount = 2 ** tripleCount;
  const quartetMasks = subsetsOfSize(vertexCount, 4).map(vertices => {
    let mask = 0;
    triples.forEach((edge, index) => {
      if (edge.every(vertex => vertices.includes(vertex))) {
        mask |= 1 << index;
      }
    });
    return mask;
  });
  const conflictsByEdge = triples.map((edge, index) => {
    let mask = 0;
    triples.forEach((otherEdge, otherIndex) => {
      const commonVertices = edge.filter(vertex => otherEdge.includes(vertex)).length;
      if (index !== otherIndex && commonVertices >= 2) {
        mask |= 1 << otherIndex;
      }
    });
    return mask;
  });

  const edgeCounts = new Uint8Array(graphCount);
  const hasPairConflict = new Uint8Array(graphCount);
  const distanceToClean = new Int8Array(graphCount).fill(-1);
  const linearHosts = [];
  const cleanTargets = [];
  const queue = new Int32Array(graphCount);
  let queueEnd = 0;

  for (let mask = 0; mask < graphCount; mask++) {
    if (mask !== 0) {
      const remainingMask = mask & (mask - 1);
      const firstIndex = 31 - Math.clz32(mask & -mask);
      edgeCounts[mask] = edgeCounts[remainingMask] + 1;
      const firstConflicts = (conflictsByEdge[firstIndex] & remainingMask) !== 0;
      hasPairConflict[mask] = Number(Boolean(hasPairConflict[remainingMask]) || firstConflicts);
    }

    let isClean = true;
    let isLinear = true;
    for (const quartetMask of quartetMasks) {
      const faceCount = edgeCounts[mask & quartetMask];
      if (faceCount === 1 || faceCount === 4) {
        isClean = false;
      }
      if (faceCount >= 2) {
        isLinear = false;
      }
      if (!isClean && !isLinear) {
        break;
      }
    }

    check(isLinear === !hasPairConflict[mask], "intersection and quartet tests differ");
    if (isLinear) {
      linearHosts.push(mask);
    }
    if (isClean) {
      cleanTargets.push(mask);
      queue[queueEnd++] = mask;
      distanceToClean[mask] = 0;
    }
  }

  // A hypercube edge toggles one triple. Starting at every clean target
  // computes the minimum edit distance for every labeled graph.
  for (let queueIndex = 0; queueIndex < queueEnd; queueIndex++) {
    const mask = queue[queueIndex];
    for (let edgeIndex = 0; edgeIndex < tripleCount; edgeIndex++) {
      const neighbor = mask ^ (1 << edgeIndex);
      if (distanceToClean[neighbor] === -1) {
        distanceToClean[neighbor] = distanceToClean[mask] + 1;
        queue[queueEnd++] = neighbor;
      }
    }
  }
  check(queueEnd === graphCount, "hypercube BFS incomplete");

  let uniqueEmpty = 0;
  let uniqueNonempty = 0;
  let nonunique = 0;
  let emptyOptimal = 0;
  let checkedPairs = 0;
  const histogram = {};
  const parity = vertexCount === 6 ? sixVertexParityOrbit(triples) : null;
  const observedTies = new Set();
  const extensionsPerTriple = Math.max(0, vertexCount - 3);

  for (const hostMask of linearHosts) {
    const hostEdgeCount = edgeCounts[hostMask];
    if (vertexCount >= 4) {
      check(distanceToClean[hostMask] === hostEdgeCount, "empty repair not distance-optimal");
    } else {
      check(distanceToClean[hostMask] === 0, "a host with no quartet must be clean");
    }

    // Compute all minimizers independently from the BFS by comparing the
    // actual symmetric difference with every clean labeled target.
    let bestCost = Infinity;
    let optima = [];
    for (const targetMask of cleanTargets) {
      const cost = edgeCounts[hostMask ^ targetMask];
      const retained = edgeCounts[hostMask & targetMask];
      const added = edgeCounts[targetMask & ~hostMask];
      check(extensionsPerTriple * retained <= 3 * added, "quantitative incidence inequality");
      if (cost < bestCost) {
        bestCost = cost;
        optima = [targetMask];
      } else if (cost === bestCost) {
        optima.push(targetMask);
      }
      checkedPairs++;
    }

    check(distanceToClean[hostMask] === bestCost, "BFS and direct symmetric-difference distances differ");
    if (optima.includes(0)) {
      emptyOptimal++;
    }
    if (optima.length > 1) {
      nonunique++;
    } else if (optima[0] === 0) {
      uniqueEmpty++;
    } else {
      uniqueNonempty++;
    }

    const key = [hostEdgeCount, bestCost, optima.length].join("/");
    histogram[key] = (histogram[key] || 0) + 1;

    if (parity) {
      if (optima.length > 1) {
        const expectedPartner = parity.partnerByHost.get(hostMask);
        check(
          expectedPartner !== undefined && optima.length === 2 &&
            optima.includes(0) && optima.includes(expectedPartner),
          "six-vertex tie outside the parity classification",
        );
        observedTies.add(hostMask);
      } else {
        check(!parity.partnerByHost.has(hostMask), "missed orbit tie");
      }
    }
  }

  if (parity) {
    check(
      observedTies.size === parity.partnerByHost.size &&
        observedTies.size === 30 && parity.report.stabilizer === 24,
      "incomplete classification",
    );
  }

  const row = {
    n: vertexCount,
    triples: tripleCount,
    all_graphs: graphCount,
    clean_graphs: cleanTargets.length,
    linear_hosts: linearHosts.length,
    linear_clean_pairs_checked: checkedPairs,
    empty_is_an_optimum: emptyOptimal,
    unique_empty: uniqueEmpty,
    unique_nonempty: uniqueNonempty,
    nonunique,
    "hosts_by_edges/distance/number_of_optima": histogram,
  };
  if (parity) {
    row.six_vertex_classification = {
      ...parity.report,
      all_ties_exactly_empty_and_orbit_partner: true,
    };
  }
  return row;
}

function latinWitness(partSize) {
  const vertexCount = 3 * partSize;
  const host = new Set();
  const target = new Set();
  const tripleCode = (a, b, c) => a + vertexCount * b + vertexCount ** 2 * c;

  for (let a = 0; a < partSize; a++) {
    for (let b = 0; b < partSize; b++) {
      for (let c = 0; c < partSize; c++) {
        const code = tripleCode(a, partSize + b, 2 * partSize + c);
        target.add(code);
        if ((a + b) % partSize === c) {
          host.add(code);
        }
      }
    }
  }

  let singleEdgeQuartets = 0;
  let twoEdgeQuartets = 0;
  for (const [a, b, c, d] of subsetsOfSize(vertexCount, 4)) {
    const faces = [tripleCode(a, b, c), tripleCode(a, b, d), tripleCode(a, c, d), tripleCode(b, c, d)];
    const hostCount = faces.filter(face => host.has(face)).length;
    const targetCount = faces.filter(face => target.has(face)).length;
    check(hostCount <= 1 && (targetCount === 0 || targetCount === 2), "Latin host or complete tripartite target");
    if (hostCount === 1) {
      singleEdgeQuartets++;
    }
    if (targetCount === 2) {
      twoEdgeQuartets++;
    }
  }

  const edits = target.size - host.size;
  check(singleEdgeQuartets === host.size * Math.max(0, vertexCount - 3), "linear host quartet count");
  check(3 * (edits - host.size) === (vertexCount - 6) * host.size, "sharp retention bound");
  return {
    t: partSize,
    n: vertexCount,
    host_edges: host.size,
    target_edges: target.size,
    edits,
    single_edge_host_quartets: singleEdgeQuartets,
    two_edge_target_quartets: twoEdgeQuartets,
  };
}

const result = {
  schema: 1,
  definition: "Clean forbids exactly one and all four faces on any four vertices.",
  method: "Exhaustive labeled hypercube distance and independent full scans of all clean targets.",
  finite: [0, 1, 2, 3, 4, 5, 6].map(census),
  latin_witnesses: [2, 3, 4, 5, 6, 7, 8, 9].map(latinWitness),
  interpretation: "For n=0,1,2 the empty graph is the sole graph. At n=3 the nonempty triple is already clean and has unique optimum itself at distance zero. For n=4,5,6 empty is always a nearest clean graph; the exact n=6 ties are the 30 parity hosts shown above. Higher-order uniqueness follows from the separate incidence proof, not finite extrapolation.",
};
console.log(JSON.stringify(result, null, 2));
