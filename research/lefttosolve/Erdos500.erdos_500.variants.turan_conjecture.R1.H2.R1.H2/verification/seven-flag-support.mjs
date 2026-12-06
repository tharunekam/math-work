#!/usr/bin/env node
// Usage: node seven-flag-support.mjs path/to/the/stock-accepted-H1-proof.lean
import {readFileSync} from "node:fs";
import {createHash} from "node:crypto";

// The shared six-slot evaluator below is the same source used by verify_flag_penalty.mjs.
function makeProblem() {
  const vertices = [0, 1, 2, 3, 4, 5];
  const triples = [];
  const index = new Int8Array(64).fill(-1);
  for (let a = 0; a < 6; a++) for (let b = a + 1; b < 6; b++) {
    for (let c = b + 1; c < 6; c++) {
      index[1 << a | 1 << b | 1 << c] = triples.length;
      triples.push([a, b, c]);
    }
  }
  function selections(sequence, count) {
    if (count === 0) return [[]];
    return sequence.flatMap((v, i) =>
      selections(sequence.slice(i + 1), count - 1).map(rest => [v, ...rest]));
  }
  function permutations(sequence) {
    if (sequence.length === 0) return [[]];
    return sequence.flatMap((v, i) => permutations(sequence.filter((_, j) => j !== i))
      .map(rest => [v, ...rest]));
  }
  const edgeIndex = (a, b, c) => index[1 << a | 1 << b | 1 << c];
  const quartetMasks = selections(vertices, 4).map(q =>
    selections(q, 3).reduce((bits, t) => bits | 1 << edgeIndex(...t), 0));
  const perms = permutations(vertices);
  function coordinateMap(p) {
    return triples.map(t => edgeIndex(...t.map(v => p[v])));
  }
  function bitTransform(map) {
    const halves = [new Int32Array(1024), new Int32Array(1024)];
    for (let h = 0; h < halves.length; h++) for (let z = 1; z < 1024; z++) {
      const lsb = z & -z;
      const coordinate = 10 * h + 31 - Math.clz32(lsb);
      halves[h][z] = halves[h][z ^ lsb] | 1 << map[coordinate];
    }
    return mask => halves[0][mask & 1023] | halves[1][mask >>> 10];
  }
  return {vertices, triples, edgeIndex, quartetMasks, perms, coordinateMap, bitTransform};
}

function flagVectors(source, name, next, dimension) {
  const start = source.indexOf("def " + name + " : ℕ → ");
  const stop = source.indexOf(next, start);
  if (start < 0 || stop < 0) throw Error("Missing flag vector declaration " + name);
  const table = Array.from({length: 64}, () => Array(dimension).fill(0));
  for (const line of source.slice(start, stop).split("\n")) {
    const rule = line.match(/^  \| ([0-9 |]+) => ⟨([-0-9,]+)⟩$/);
    if (!rule) continue;
    const vector = rule[2].split(",").map(Number);
    if (vector.length !== dimension) throw Error("Wrong vector dimension");
    for (const key of rule[1].split(" | ")) table[Number(key)] = vector;
  }
  return table;
}

function coefficientMatrix(source, name, next, dimension) {
  const start = source.indexOf("def " + name + " ");
  const stop = source.indexOf(next, start);
  if (start < 0 || stop < 0) throw Error("Missing bilinear form " + name);
  const matrix = Array.from({length: dimension}, () => Array(dimension).fill(0));
  for (const line of source.slice(start, stop).split("\n")) {
    const row = line.match(/^\s*x\.[xg]([1-9])\*\(([^()]+)\)/);
    if (!row) continue;
    for (const term of row[2].replaceAll("-", "+-").split("+").filter(Boolean)) {
      const coefficient = term.match(/^(-?)(?:(\d+)\*)?y\.[xg]([1-9])$/);
      if (!coefficient) throw Error("Unexpected bilinear term " + term);
      const magnitude = Number(coefficient[2] || 1);
      matrix[Number(row[1])-1][Number(coefficient[3])-1] =
        coefficient[1] === "-" ? -magnitude : magnitude;
    }
  }
  if (matrix.some(row => row.every(x => x === 0))) throw Error("Missing coefficient row");
  return matrix;
}

function bilinear(x, matrix, y) {
  return matrix.reduce((total, row, i) =>
    total + row.reduce((sum, coefficient, j) => sum + x[i] * coefficient * y[j], 0), 0);
}

function scoring(source) {
  const first = flagVectors(source, "first", "def second", 4);
  const second = flagVectors(source, "second", "/-- The bilinear", 6);
  const firstMatrix = [[32,-4,-22,25],[-4,16,1,-13],[-22,1,17,-17],[25,-13,-17,27]];
  const secondMatrix = [[64,-20,6,-42,44],[-20,40,25,-41,-19],[6,25,28,-55,-1],
    [-42,-41,-55,131,-18],[44,-19,-1,-18,33]];
  const firstCost = new Int32Array(4096), secondCost = new Int32Array(4096);
  for (let x = 0; x < 64; x++) for (let y = 0; y < 64; y++) {
    firstCost[64*x+y] = 3*bilinear(first[x], firstMatrix, first[y]);
    secondCost[64*x+y] = 36*second[x][0]*second[y][0] +
      3*bilinear(second[x].slice(1), secondMatrix, second[y].slice(1));
  }
  const literalFirst = coefficientMatrix(source, "firstCross", "def secondCross", 4);
  const literalSecond = coefficientMatrix(source, "secondCross", "def rootType", 5);
  function literalCorrection(root, x, y) {
    if (root === 1) return 3 * bilinear(first[x], literalFirst, first[y]);
    if (root === 3) return 36 * second[x][0]*second[y][0] +
      3 * bilinear(second[x].slice(1), literalSecond, second[y].slice(1));
    return 0;
  }
  function atIdentity(mask) {
    const bit = i => (mask >>> i) & 1;
    const pack = indices => indices.reduce((value, i, j) => value | (bit(i) << j), 0);
    const root = pack([0,1,4,10]);
    let correction = 0;
    if (root === 1 || root === 3) {
      const x = pack([2,5,7,11,13,16]), y = pack([3,6,8,12,14,17]);
      correction = (root === 1 ? firstCost : secondCost)[64*x+y];
    }
    return 8*(9*bit(0)-4)*(1-bit(7)) - correction;
  }
  return {atIdentity, literalCorrection};
}

function bitCount(x) {
  let count = 0;
  while (x) { x &= x-1; count++; }
  return count;
}

function orbitCensus(problem, atIdentity) {
  const swaps = [];
  for (let j = 0; j < 5; j++) {
    const p = [...problem.vertices];
    [p[j],p[j+1]] = [p[j+1],p[j]];
    swaps.push(problem.bitTransform(problem.coordinateMap(p)));
  }
  const seen = new Uint8Array(1 << 20);
  const rows = [];
  for (let rep = 0; rep < seen.length; rep++) {
    if (seen[rep]) continue;
    const orbit = [rep];
    seen[rep] = 1;
    let subtotal = 0;
    for (let cursor = 0; cursor < orbit.length; cursor++) {
      const mask = orbit[cursor];
      subtotal += atIdentity(mask);
      for (const swap of swaps) {
        const other = swap(mask);
        if (!seen[other]) { seen[other] = 1; orbit.push(other); }
      }
    }
    const quartets = [0,0,0,0,0];
    for (const q of problem.quartetMasks) quartets[bitCount(rep & q)]++;
    if (720 % orbit.length) throw Error("Invalid orbit size");
    rows.push({rep, size: orbit.length, b: quartets[3], quartets,
      total: subtotal * (720 / orbit.length)});
  }
  return rows;
}

// Recompute each eligible total from its 720 actual vertex orderings. This path
// reads the bilinear coefficients from the accepted Lean text and accesses a
// triple by its three vertices; it never uses orbit multiplicities or slot masks.
function verifyDirect(problem, eligible, source, literalCorrection) {
  const rootTriples = [[0,1,2],[0,1,3],[0,2,3],[1,2,3]];
  const pairs = [[0,1],[0,2],[0,3],[1,2],[1,3],[2,3]];
  const layouts = problem.perms.map(p => {
    const edge = (a,b,c) => problem.edgeIndex(p[a],p[b],p[c]);
    return {root: rootTriples.map(t => edge(...t)),
      x: pairs.map(([a,b]) => edge(a,b,4)), y: pairs.map(([a,b]) => edge(a,b,5)),
      first: edge(0,1,2), second: edge(0,3,4)};
  });
  function total(mask) {
    const edge = i => Math.floor(mask / (2**i)) % 2;
    const value = coordinates => coordinates.reduce((sum,i,j) => sum + (2**j)*edge(i), 0);
    let sum = 0;
    for (const layout of layouts) {
      const root = value(layout.root);
      sum += 8*(9*edge(layout.first)-4)*(1-edge(layout.second));
      if (root === 1 || root === 3) sum -= literalCorrection(root, value(layout.x), value(layout.y));
    }
    return sum;
  }
  for (const row of eligible) {
    if (total(row.rep) !== row.total) throw Error("Independent score mismatch: " + row.rep);
  }
  const theorems = [...source.matchAll(/theorem score_H(\d+) : totalScore (\d+) = (-?\d+) := by/g)];
  if (theorems.length !== 34) throw Error("Missing accepted kernel reference score");
  for (const [,label,mask,score] of theorems) {
    if (total(Number(mask)) !== Number(score)) throw Error("Stock mismatch at H" + label);
  }
  return {direct_eligible_classes: eligible.length, comparisons: eligible.length * layouts.length,
    stock_table_rows: theorems.length, negative_score_classes: eligible.filter(r => r.total < 0).length};
}


function verifySeven(source) {
  const problem = makeProblem();
  const scoringTables = scoring(source);
  const rows = orbitCensus(problem, scoringTables.atIdentity);
  const eligible = rows.filter(r => r.quartets[0] === 0);
  const sixChecks = verifyDirect(problem, eligible, source, scoringTables.literalCorrection);
  const maskScores = new Int32Array(1 << 20);
  const permutations = problem.perms.map(p => problem.bitTransform(problem.coordinateMap(p)));
  for (const r of eligible) for (const perm of permutations) maskScores[perm(r.rep)] = r.total;

  const pairs = [];
  const allTriples = [];
  for (let i = 0; i < 7; i++) for (let j = i + 1; j < 7; j++) {
    if (j < 6) pairs.push([i, j]);
    for (let k = j + 1; k < 7; k++) allTriples.push([i, j, k]);
  }
  const pairIndex = (a, b) => pairs.findIndex(([i, j]) => i === a && j === b);
  const coordinates = problem.triples.map(([a,b,c]) => [pairIndex(a,b), pairIndex(a,c), pairIndex(b,c)]);
  // A deletion is encoded on its six surviving labels in ascending order.
  const deletions = Array.from({length: 6}, (_, v) =>
    allTriples.filter(t => !t.includes(v)).map(([a,b,c]) =>
      c === 6 ? [true, pairIndex(a,b)] : [false, problem.edgeIndex(a,b,c)]));
  const linkPart = deletions.map(() => new Uint32Array(1 << 15));
  const types = Array.from({length: 4}, () => new Uint32Array(1 << 15));
  for (let l = 0; l < 1 << 15; l++) {
    for (let v = 0; v < 6; v++) {
      linkPart[v][l] = deletions[v].reduce((mask, [newEdge, j], i) =>
        newEdge && ((l >> j) & 1) === 0 ? mask | (1 << i) : mask, 0);
    }
    for (const [t, [i,j,k]] of coordinates.entries()) {
      const faces = ((l >> i) & 1) + ((l >> j) & 1) + ((l >> k) & 1);
      types[faces][l] |= 1 << t;
    }
  }
  const pop = new Uint8Array(1 << 20);
  for (let x = 1; x < pop.length; x++) pop[x] = pop[x >> 1] + (x & 1);
  const histogram = new Map();
  const tight = new Map();
  let labeled = 0, cases = 0, summed = 0, baseline = 0, checkedEquality = 0;
  for (const r of eligible) {
    const h = r.rep, g = ((1 << 20) - 1) ^ h;
    const basePart = deletions.map(coords => coords.reduce((mask, [newEdge, j], i) =>
      !newEdge && ((h >> j) & 1) ? mask | (1 << i) : mask, 0));
    let validExtensions = 0;
    for (let l = 0; l < 1 << 15; l++) {
      if (types[3][l] & g) continue;
      validExtensions++;
      const e = pop[g] + pop[l];
      const b = r.b + pop[types[0][l] & g] + pop[types[1][l] & h];
      const p = 3*r.quartets[1] + r.quartets[2] + pop[types[2][l]] + 3*pop[types[3][l]]
        + pop[types[1][l] & g] + 2*pop[types[2][l] & g];
      let u = r.total;
      for (let v = 0; v < 6; v++) u += maskScores[basePart[v] | linkPart[v][l]];
      const slack = 453600 + 110880*e - 35280*p + u - 44496*b;
      if (slack < 0) throw Error("Negative rational support slack");
      const first = (e*36+b)*106+p;
      // The verified six-slot table bounds |U| by 7*14400 < 2^17.
      if (Math.abs(u) >= 131072) throw Error("Score outside signature key");
      const key = first*262144 + u + 131072;
      histogram.set(key, (histogram.get(key) ?? 0) + r.size);
      cases++;
      labeled += r.size;
      summed += r.size*u;
      if (slack !== 0) continue;

      // For every equality branch, recompute all seven complements straight from original edges.
      const survivors = allTriples.filter(([a,b,c]) => c === 6
        ? ((l >> pairIndex(a,b)) & 1) : ((g >> problem.edgeIndex(a,b,c)) & 1));
      const scores = [];
      for (let v = 0; v < 7; v++) {
        const vertices = [0,1,2,3,4,5,6].filter(x => x !== v);
        let complement = 0;
        for (const [i, t] of problem.triples.entries()) {
          const face = t.map(j => vertices[j]);
          if (!survivors.some(s => s.every((x, k) => x === face[k]))) complement |= 1 << i;
        }
        scores.push(maskScores[complement]);
      }
      if (scores.reduce((a,q) => a+q, 0) !== u) throw Error("Equality deletion scores disagree");
      checkedEquality++;
      if (!tight.has(key)) tight.set(key, {e,b,p,u, labeled: 0, extensions: 0, H: h, link: l, scores});
      const row = tight.get(key);
      row.labeled += r.size;
      row.extensions++;
    }
    // Exchangeability counts each deletion as often as deleting the distinguished last label.
    baseline += 7 * r.total * r.size * validExtensions;
  }
  if (!Number.isSafeInteger(summed) || summed !== baseline) throw Error("Deletion total check failed");
  const certificate = [
    [7,28,0,16128,2715], [18,12,54,-10368,280],
    [15,0,60,0,6503], [21,7,70,-1008,40560]
  ];
  const eq = [...tight.values()].sort((a,b) => a.e-b.e);
  if (eq.length !== 4 || !certificate.every(([e,b,p,u]) =>
      eq.some(r => r.e === e && r.b === b && r.p === p && r.u === u))) {
    throw Error("Primal support changed");
  }
  const den = certificate.reduce((s,r) => s+r[4], 0);
  const moment = [0,1,2,3].map(i => certificate.reduce((s,r) => s+r[4]*r[i],0));
  if (den !== 50058 || 9*moment[0] !== 175*den || 27*moment[2] !== 1750*den ||
      moment[3] !== 0 || 8343*moment[1] !== 1730*35*den) throw Error("Primal moment identity failed");
  const entries = [...histogram.entries()].sort((a,b) => a[0]-b[0]);
  return {
    schema: 1, six_score_check: sixChecks, signature_key: "262144*((36*e+b)*106+P)+U+131072",
    labeled_hosts: labeled, reduced_extensions: cases, signatures: histogram.size,
    signature_multiplicity_sha256: digest(JSON.stringify(entries)),
    all_deletion_score_sum: summed, independent_fixed_deletion_sum: baseline,
    local: "44496 b <= 453600 + 110880 e - 35280 P + U",
    global: "103 c <= 30 + 270 g - 514 g^2",
    assumptions: ["E e = 35 g", "E P >= 210 g^2", "E U <= 40320 g(5 - 9 g)"],
    threshold: "g >= 5/9", upper_bound: "1730/8343", gain_over_28_div_135: "2/41715",
    equality_redecoded: checkedEquality, equality: eq,
    primal_columns: ["e","b","P","U","numerator"], primal: certificate, primal_denominator: den,
    score_definition: "Sum over the seven vertex deletions of W251Flags.totalScore of the six-vertex complement.",
    status: "Numerically verified coefficient and optimal moment relaxation. No Lean kernel claim."
  };
}

const path = process.argv[2];
if (!path) throw Error("Expected a path to the accepted W251 Lean source");
const digest = s => createHash("sha256").update(s).digest("hex");
const contents = readFileSync(path);
if (digest(contents) !== "07459738c04cb71f2500af139f7ef940f3f1ec6acf4c69d26845725ab31da9f0") {
  throw Error("Incorrect W251 proof source");
}
console.log(JSON.stringify(verifySeven(contents.toString("utf8")), null, 2));
