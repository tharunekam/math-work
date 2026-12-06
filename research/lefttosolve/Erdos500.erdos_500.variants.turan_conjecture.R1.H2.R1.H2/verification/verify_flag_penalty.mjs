#!/usr/bin/env node
// Reproduce the unrestricted six-vertex flag penalty from the accepted H1 file.
// Usage: node verify_flag_penalty.mjs PATH_TO_ACCEPTED_H1.lean > flag-penalty-census.json
import {readFileSync} from "node:fs";
import {createHash} from "node:crypto";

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

function greedyCertificate(rows) {
  const {perms, coordinateMap, bitTransform, quartetMasks} = makeProblem();
  const canonical = new Set(rows.filter(r => r.quartets[0] === 0).map(r => r.rep));
  const highReps = [...new Set([...canonical].map(m => m >>> 10))].sort((a,b) => a-b);
  const highQuads = quartetMasks.filter(q => (q & 1023) === 0).map(q => q >>> 10);
  const highCandidates = [];
  for (let m = 0; m < 1024; m++) {
    if (highQuads.every(q => (m & q) !== 0) && !highReps.includes(m)) highCandidates.push(m);
  }
  const lowCandidates = [];
  for (const q of highReps) for (let r = 0; r < 1024; r++) {
    const m = 1024*q+r;
    if (quartetMasks.every(q => (q & m) !== 0) && !canonical.has(m)) lowCandidates.push(m);
  }
  function choose(masks, pool, high) {
    // Pull each coordinate along p, exactly as W251Six.relabel does.
    const maps = pool.map(perm => {
      const sources = coordinateMap(perm);
      const reverse = Array.from({length:20},(_,i) => sources.indexOf(i));
      const pushBits = bitTransform(reverse);
      return {perm, sources, transform: high ? m => pushBits(m << 10) >>> 10 : pushBits};
    });
    let left = masks;
    const moves = [];
    while (left.length) {
      let bestCount = 0, best;
      for (const p of maps) {
        let count = 0;
        for (const m of left) if (p.transform(m) < m) count++;
        if (count > bestCount) {bestCount = count; best = p;}
      }
      if (bestCount === 0) throw Error('uncovered nonminimal mask ' + left[0]);
      moves.push({perm: best.perm, sources: best.sources});
      left = left.filter(m => best.transform(m) >= m);
    }
    return moves;
  }
  return {highReps, highMoves: choose(highCandidates, perms.filter(p=>p[0]===0),true),
    lowMoves:choose(lowCandidates, perms, false), counts:[highCandidates.length,lowCandidates.length]};
}

function summarize(source, sourceIdentity) {
  const problem = makeProblem(), {atIdentity, literalCorrection} = scoring(source);
  const rows = orbitCensus(problem, atIdentity);
  const eligible = rows.filter(r => r.quartets[0] === 0);
  const clean = eligible.filter(r => r.b === 0), defective = eligible.filter(r => r.b > 0);
  const direct = verifyDirect(problem, eligible, source, literalCorrection);
  const normalization = greedyCertificate(rows);
  const best = defective.reduce((a,b) => -b.total*a.b > -a.total*b.b ? b : a);
  const optimal = defective.filter(r => -r.total*best.b === -best.total*r.b);
  const strata = [];
  for (let b = 0; b <= 15; b++) {
    const group = eligible.filter(r => r.b === b);
    if (!group.length) continue;
    const min = Math.min(...group.map(r => r.total));
    strata.push({b, classes: group.length, labeled: group.reduce((s,r) => s+r.size, 0), min,
      min_reps: group.filter(r => r.total === min).map(r => r.rep)});
  }
  const gcd = (a,b) => b === 0 ? a : gcd(b,a%b);
  const divisor = gcd(-best.total,best.b);
  return {
    schema: 1, source: sourceIdentity,
    scope: {masks: "Twenty bits on triples in lexicographic order on six vertices",
      eligible: "Every quartet contains at least one edge",
      b: "Number of quartets containing exactly three edges",
      integer_score: "W251Flags.totalScore as summed, without averaging"},
    counts: {all_classes: rows.length, all_labeled: rows.reduce((s,r) => s+r.size, 0),
      eligible_classes: eligible.length, eligible_labeled: eligible.reduce((s,r) => s+r.size, 0),
      clean_classes: clean.length, clean_labeled: clean.reduce((s,r) => s+r.size, 0),
      clean_minimum: Math.min(...clean.map(r => r.total))},
    sharp_coefficient: {numerator: -best.total/divisor, denominator: best.b/divisor},
    maximizers: optimal.map(r => ({...r, edges: problem.triples.filter((_,i) => (r.rep>>>i)&1)})),
    per_b: strata, independent_direct_recheck: direct,
    normal_form: {high_representatives: normalization.highReps, high_moves: normalization.highMoves.length,
      full_moves: normalization.lowMoves.length, nonminimal_lows_covered: normalization.counts[1]},
    kernel_status: "Pending for this extension. Last independent column cross-check covers all 34 integer scores recorded by the accepted H1 source."
  };
}

if (process.argv.length !== 3) throw Error("Expected the path to the accepted H1 Lean file");
const bytes = readFileSync(process.argv[2]);
const hash = (algorithm, data) => createHash(algorithm).update(data).digest("hex");
const gitBlob = hash("sha1", Buffer.concat([Buffer.from("blob " + bytes.length + "\0"), bytes]));
if (gitBlob !== "6bcd377e52919d114d748e75b07268d7fc8c48fd") throw Error("Wrong accepted H1 blob");
const identity = {git_blob: gitBlob, bytes: bytes.length, sha256: hash("sha256", bytes)};
console.log(JSON.stringify(summarize(bytes.toString("utf8"), identity), null, 2));
