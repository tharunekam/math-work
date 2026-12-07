/* Exact Boolean encoding for the signed thirteen-point templates.
 * The search engine is Meteor's MIT-licensed MiniSat build.
 * Every returned witness is rechecked directly from the arc matrix.
 * An UNSAT result remains computational evidence pending proof extraction.
 */

function buildTemplate(profile) {
  const n = profile.vertices;
  if (!Number.isInteger(n) || n < 3 || n > 13) throw Error("Expected 3 to 13 vertices");
  if (profile.signedDegrees.length !== n || !profile.signedDegrees.every(Number.isInteger)) {
    throw Error("Invalid signed-degree vector");
  }
  const seenHoles = new Set();
  for (const mask of profile.holes) {
    let bits = 0;
    for (let v = 0; v < n; v++) bits += Number(Boolean(mask & (1 << v)));
    if (!Number.isInteger(mask) || mask <= 0 || mask >= (1 << n) || bits !== 3 || seenHoles.has(mask)) {
      throw Error("Invalid or duplicate hole");
    }
    seenHoles.add(mask);
  }
  if (profile.maximumRow !== undefined &&
      (!Number.isInteger(profile.maximumRow) || profile.maximumRow < 0 || profile.maximumRow >= n)) {
    throw Error("Invalid outgoing-row bound");
  }
  const grouped = new Set();
  for (const group of profile.symmetryGroups || []) {
    for (const v of group) {
      if (!Number.isInteger(v) || v < 0 || v >= n || grouped.has(v)) {
        throw Error("Invalid symmetry group");
      }
      grouped.add(v);
      if (profile.signedDegrees[v] !== profile.signedDegrees[group[0]] ||
          profile.holes.some(mask => Boolean(mask & (1 << v)) !== Boolean(mask & (1 << group[0])))) {
        throw Error("Symmetry group changes the input constraints");
      }
    }
  }
  if (profile.pinnedArcs &&
      (profile.pinnedArcs.length !== n || profile.pinnedArcs.some(row =>
        row.length !== n || row.some(value => typeof value !== "boolean")))) {
    throw Error("Invalid pinned arc matrix");
  }
  if (profile.exactOutgoingDegrees &&
      (profile.exactOutgoingDegrees.length !== n ||
       profile.exactOutgoingDegrees.some(d => !Number.isInteger(d) || d < 0 || d >= n))) {
    throw Error("Invalid exact outgoing-degree vector");
  }
  if (profile.maximumSignedCodegree !== undefined && !Number.isInteger(profile.maximumSignedCodegree)) {
    throw Error("Invalid signed-codegree bound");
  }
  const clauses = [];
  let variables = 0;
  const fresh = () => ++variables;
  const add = (...terms) => clauses.push(terms);
  const arcs = Array.from({ length: n }, () => Array(n).fill(0));
  for (let i = 0; i < n; i++) {
    for (let j = 0; j < n; j++) {
      if (i !== j) arcs[i][j] = fresh();
    }
  }
  for (let i = 0; i < n; i++) {
    for (let j = i + 1; j < n; j++) add(-arcs[i][j], -arcs[j][i]);
  }

  function totalizer(literals) {
    if (literals.length <= 1) return literals.slice();
    const midpoint = Math.floor(literals.length / 2);
    const left = totalizer(literals.slice(0, midpoint));
    const right = totalizer(literals.slice(midpoint));
    const merged = Array.from({ length: literals.length }, fresh);
    for (let i = 0; i <= left.length; i++) {
      for (let j = 0; j <= right.length; j++) {
        if (i + j > 0) {
          const forward = [merged[i + j - 1]];
          if (i > 0) forward.push(-left[i - 1]);
          if (j > 0) forward.push(-right[j - 1]);
          clauses.push(forward);
        }
        if (i + j < merged.length) {
          const backward = [-merged[i + j]];
          if (i < left.length) backward.push(left[i]);
          if (j < right.length) backward.push(right[j]);
          clauses.push(backward);
        }
      }
    }
    return merged;
  }

  function exactCount(literals, target) {
    if (!Number.isInteger(target) || target < 0 || target > literals.length) {
      clauses.push([]);
      return;
    }
    const counts = totalizer(literals);
    if (target > 0) add(counts[target - 1]);
    if (target < counts.length) add(-counts[target]);
  }

  const holes = new Set(profile.holes);
  const triples = [];
  const forkByMask = new Map();
  const incidentForks = Array.from({ length: n }, () => []);
  const holeDegrees = Array(n).fill(0);
  for (let i = 0; i < n; i++) {
    for (let j = i + 1; j < n; j++) {
      for (let k = j + 1; k < n; k++) {
        const vertices = [i, j, k];
        const mask = (1 << i) | (1 << j) | (1 << k);
        const witnesses = vertices.map(center => {
          const others = vertices.filter(v => v !== center);
          const first = arcs[center][others[0]];
          const second = arcs[center][others[1]];
          const witness = fresh();
          add(-witness, first);
          add(-witness, second);
          add(witness, -first, -second);
          return witness;
        });
        const fork = fresh();
        for (const witness of witnesses) add(-witness, fork);
        add(-fork, ...witnesses);
        for (const v of vertices) incidentForks[v].push(fork);
        if (holes.has(mask)) {
          add(-fork);
          for (const v of vertices) holeDegrees[v]++;
        }
        forkByMask.set(mask, fork);
        triples.push({ vertices, mask, fork });
      }
    }
  }

  function ordinaryLiteral(mask) {
    if (!forkByMask.has(mask) || holes.has(mask)) {
      throw Error("An ordinary-triple constraint has an invalid mask");
    }
    return -forkByMask.get(mask);
  }
  for (const mask of profile.fixedOrdinary || []) add(ordinaryLiteral(mask));
  for (const count of profile.ordinaryCounts || []) {
    if (new Set(count.masks).size !== count.masks.length) throw Error("Repeated counted triple");
    exactCount(count.masks.map(ordinaryLiteral), count.target);
  }
  const countedPairs = new Set();
  for (const count of profile.pairCounts || []) {
    const [i, j] = count.vertices;
    if (!Number.isInteger(i) || !Number.isInteger(j) || i < 0 || j <= i || j >= n) {
      throw Error("Invalid counted vertex pair");
    }
    const key = i * n + j;
    if (countedPairs.has(key)) throw Error("Repeated counted vertex pair");
    countedPairs.add(key);
    const literals = triples.filter(triple =>
      triple.vertices.includes(i) && triple.vertices.includes(j) && !holes.has(triple.mask))
      .map(triple => -triple.fork);
    exactCount(literals, count.ordinary);
  }

  const expectedForkDegrees = [];
  for (let v = 0; v < n; v++) {
    const target = (n - 1) * (n - 2) / 2
      - profile.signedDegrees[v] - 2 * holeDegrees[v];
    expectedForkDegrees.push(target);
    if (profile.exactOutgoingDegrees) {
      const incoming = [];
      for (let u = 0; u < n; u++) {
        if (u === v) continue;
        for (let repeated = 0; repeated < profile.exactOutgoingDegrees[u] - 1; repeated++) {
          incoming.push(arcs[u][v]);
        }
      }
      const degree = profile.exactOutgoingDegrees[v];
      exactCount(incoming, target - degree * (degree - 1) / 2);
    } else {
      exactCount(incidentForks[v], target);
    }
  }

  let uncoveredFourSets = 0;
  for (let a = 0; a < n; a++) {
    for (let b = a + 1; b < n; b++) {
      for (let c = b + 1; c < n; c++) {
        for (let d = c + 1; d < n; d++) {
          const four = [a, b, c, d];
          const masks = four.map(omitted =>
            four.reduce((mask, v) => v === omitted ? mask : mask | (1 << v), 0));
          if (masks.some(mask => holes.has(mask))) {
            if (profile.noBlankFourSets) {
              add(...four.flatMap(u => four.filter(v => v !== u).map(v => arcs[u][v])));
            }
            continue;
          }
          add(...masks.map(mask => forkByMask.get(mask)));
          uncoveredFourSets++;
        }
      }
    }
  }

  const outgoingCounts = [];
  for (let v = 0; v < n; v++) {
    const counts = totalizer(arcs[v].filter(Boolean));
    outgoingCounts.push(counts);
    if (profile.exactOutgoingDegrees) {
      const degree = profile.exactOutgoingDegrees[v];
      if (degree > 0) add(counts[degree - 1]);
      if (degree < counts.length) add(-counts[degree]);
    }
    if (profile.maximumRow !== undefined && profile.maximumRow < counts.length) {
      add(-counts[profile.maximumRow]);
    }
  }

  if (profile.maximumSignedCodegree !== undefined) {
    for (let u = 0; u < n; u++) {
      for (let v = u + 1; v < n; v++) {
        const commonHoles = profile.holes.filter(mask =>
          (mask & (1 << u)) && (mask & (1 << v))).length;
        const minimumForks = n - 2 - profile.maximumSignedCodegree - 2 * commonHoles;
        const pairForks = triples.filter(triple =>
          triple.vertices.includes(u) && triple.vertices.includes(v)).map(triple => triple.fork);
        if (minimumForks > pairForks.length) {
          clauses.push([]);
        } else if (minimumForks > 0) {
          const counts = totalizer(pairForks);
          add(counts[minimumForks - 1]);
        }
      }
    }
  }

  if (profile.useMaximalityCuts) {
    for (const mask of profile.holes) {
      const vertices = [];
      for (let v = 0; v < n; v++) if (mask & (1 << v)) vertices.push(v);
      for (const u of vertices) {
        const mates = vertices.filter(v => v !== u);
        const threshold = profile.hereditaryStarThreshold || 2;
        add(outgoingCounts[u][threshold - 1], arcs[mates[0]][u], arcs[mates[1]][u]);
      }
    }
    for (let u = 0; u < n; u++) {
      for (let v = 0; v < n; v++) {
        if (u === v) continue;
        const mates = profile.holes.filter(mask =>
          (mask & (1 << u)) && (mask & (1 << v))).map(mask => {
            for (let w = 0; w < n; w++) {
              if (w !== u && w !== v && (mask & (1 << w))) return w;
            }
            throw Error("Invalid hole incidence");
          });
        if (mates.length === 0) continue;
        const holeCounts = totalizer(mates.map(w => arcs[u][w]));
        for (let t = 1; t <= holeCounts.length; t++) {
          const coefficient = profile.tiltCoefficient || 5;
          const maximumDegree = Math.floor(((2 * coefficient + 1) * t - 1) / coefficient);
          const clause = [-holeCounts[t - 1], arcs[v][u]];
          if (maximumDegree < outgoingCounts[u].length) {
            clause.push(outgoingCounts[u][maximumDegree]);
          }
          clauses.push(clause);
        }
      }
    }
  }
  if (profile.useMaximalArcRepresentative) {
    for (let u = 0; u < n; u++) {
      for (let v = 0; v < n; v++) {
        if (u !== v) add(outgoingCounts[u][0], arcs[v][u]);
      }
    }
  }

  if (profile.useSourceSetBound) {
    const allowed = new Uint8Array(1 << n);
    let maximumLowSet = 0;
    for (let mask = 0; mask < allowed.length; mask++) {
      const vertices = [];
      for (let v = 0; v < n; v++) if (mask & (1 << v)) vertices.push(v);
      let valid = true;
      if (vertices.length === 4) {
        valid = vertices.some(omitted => holes.has(mask ^ (1 << omitted)));
      } else if (vertices.length > 4) {
        valid = vertices.every(v => allowed[mask ^ (1 << v)]);
      }
      if (profile.useMaximalityCuts) {
        valid = vertices.length <= 3 && !holes.has(mask);
      }
      allowed[mask] = Number(valid);
      if (valid) maximumLowSet = Math.max(maximumLowSet, vertices.length);
    }
    const sources = outgoingCounts.map(counts => counts[1]);
    const sourceCounts = totalizer(sources);
    const minimumSources = n - maximumLowSet;
    if (minimumSources > 0) add(sourceCounts[minimumSources - 1]);
  }

  if (profile.symmetryGroups) {
    for (const group of profile.symmetryGroups) {
      for (let j = 1; j < group.length; j++) {
        const earlier = outgoingCounts[group[j - 1]];
        const later = outgoingCounts[group[j]];
        for (let k = 0; k < earlier.length; k++) add(-later[k], earlier[k]);
      }
    }
  }

  if (profile.pinnedArcs) {
    for (let i = 0; i < n; i++) {
      for (let j = 0; j < n; j++) {
        if (i !== j) add(profile.pinnedArcs[i][j] ? arcs[i][j] : -arcs[i][j]);
      }
    }
  }

  return { variables, clauses, arcs, expectedForkDegrees, uncoveredFourSets };
}

function inspectWitness(profile, arcs) {
  const n = profile.vertices;
  const holes = new Set(profile.holes);
  const signedDegrees = Array(n).fill(0);
  const forkDegrees = Array(n).fill(0);
  const ordinary = new Set();
  let forks = 0;
  let arcCount = 0;
  for (let i = 0; i < n; i++) {
    for (let j = 0; j < n; j++) {
      if (i === j && arcs[i][j]) throw Error("Loop in witness");
      if (i !== j && arcs[i][j] && arcs[j][i]) throw Error("Opposite arcs in witness");
      arcCount += Number(arcs[i][j]);
    }
  }
  for (let i = 0; i < n; i++) {
    for (let j = i + 1; j < n; j++) {
      for (let k = j + 1; k < n; k++) {
        const vertices = [i, j, k];
        const mask = (1 << i) | (1 << j) | (1 << k);
        const fork = vertices.some(v =>
          vertices.filter(w => w !== v).every(w => arcs[v][w]));
        if (fork && holes.has(mask)) throw Error("A designated hole is a fork");
        if (fork) {
          forks++;
          for (const v of vertices) forkDegrees[v]++;
        } else if (holes.has(mask)) {
          for (const v of vertices) signedDegrees[v]--;
        } else {
          ordinary.add(mask);
          for (const v of vertices) signedDegrees[v]++;
        }
      }
    }
  }
  for (let a = 0; a < n; a++) {
    for (let b = a + 1; b < n; b++) {
      for (let c = b + 1; c < n; c++) {
        for (let d = c + 1; d < n; d++) {
          const four = [a, b, c, d];
          if (four.every(omitted => ordinary.has(
              four.reduce((mask, v) => v === omitted ? mask : mask | (1 << v), 0)))) {
            throw Error("Ordinary tetrahedron in witness");
          }
        }
      }
    }
  }
  if (profile.signedDegrees.some((d, v) => d !== signedDegrees[v])) {
    throw Error("Signed degree mismatch");
  }
  const rows = arcs.map(row => row.filter(Boolean).length);
  if (profile.exactOutgoingDegrees &&
      profile.exactOutgoingDegrees.some((degree, v) => rows[v] !== degree)) {
    throw Error("Exact outgoing degree mismatch");
  }
  if (profile.maximumSignedCodegree !== undefined) {
    for (let u = 0; u < n; u++) {
      for (let v = u + 1; v < n; v++) {
        let signedCodegree = 0;
        for (let w = 0; w < n; w++) {
          if (w === u || w === v) continue;
          const mask = (1 << u) | (1 << v) | (1 << w);
          signedCodegree += ordinary.has(mask) ? 1 : holes.has(mask) ? -1 : 0;
        }
        if (signedCodegree > profile.maximumSignedCodegree) throw Error("Signed codegree exceeds its bound");
      }
    }
  }
  if (profile.noBlankFourSets) {
    for (let a = 0; a < n; a++) for (let b = a + 1; b < n; b++) {
      for (let c = b + 1; c < n; c++) for (let d = c + 1; d < n; d++) {
        const four = [a, b, c, d];
        if (four.every(u => four.every(v => !arcs[u][v]))) throw Error("Blank four-set in witness");
      }
    }
  }
  if (profile.maximumRow !== undefined && rows.some(d => d > profile.maximumRow)) {
    throw Error("Outgoing row exceeds the asserted bound");
  }
  return { vertices: n, ordinary: ordinary.size, holes: holes.size,
    forks, arcs: arcCount, signed: ordinary.size - holes.size,
    signedDegrees, forkDegrees, rows };
}

function runTemplate(profile, createMiniSat) {
  const encoding = buildTemplate(profile);
  const C = createMiniSat();
  C._createTheSolver();
  C._ensureVar(encoding.variables);
  let consistent = true;
  for (const terms of encoding.clauses) {
    const stack = C.Runtime.stackSave();
    try {
      const pointer = C.allocate((terms.length + 1) * 4, "i32", C.ALLOC_STACK);
      terms.forEach((term, i) => C.setValue(pointer + 4 * i, term, "i32"));
      C.setValue(pointer + 4 * terms.length, 0, "i32");
      if (!C._addClause(pointer)) consistent = false;
    } finally {
      C.Runtime.stackRestore(stack);
    }
  }
  const satisfiable = consistent && Boolean(C._solve());
  const result = { profile: profile.id, variables: encoding.variables,
    clauses: encoding.clauses.length, expectedForkDegrees: encoding.expectedForkDegrees,
    uncoveredFourSets: encoding.uncoveredFourSets, satisfiable };
  if (satisfiable) {
    const model = C._getSolution();
    const truth = variable => C.getValue(model + variable - 1, "i8") === 0;
    if (!encoding.clauses.every(clause =>
        clause.some(literal => literal > 0 ? truth(literal) : !truth(-literal)))) {
      throw Error("MiniSat model failed direct CNF verification");
    }
    result.arcMatrix = encoding.arcs.map(row =>
      row.map(variable => variable > 0 && truth(variable)));
    result.directVerification = inspectWitness(profile, result.arcMatrix);
  }
  return result;
}

module.exports = { buildTemplate, inspectWitness, runTemplate };
