"use strict";

// Enumerate every graph on at most six vertices up to permutation, then every
// hypergraph completion compatible with its pivot link. No SAT library is used.
// node verify-clean-links.js --write clean-links-through-six.json
// node verify-clean-links.js --check clean-links-through-six.json

function requireTrue(condition, message) {
  if (!condition) throw new Error(message);
}

function pairs(n) {
  const result = [];
  for (let b = 1; b < n; b++) for (let a = 0; a < b; a++) result.push([a,b]);
  return result;
}

function permutations(n) {
  const result = [];
  function extend(prefix, used) {
    if (prefix.length === n) {
      result.push(prefix);
      return;
    }
    for (let i = 0; i < n; i++) {
      if (!used.includes(i)) extend([...prefix,i], [...used,i]);
    }
  }
  extend([], []);
  return result;
}

function edgeIndex(a, b) {
  if (a > b) [a,b] = [b,a];
  return b * (b-1) / 2 + a;
}

function adjacent(mask, a, b) {
  return a !== b && Boolean((mask >> edgeIndex(a,b)) & 1);
}

const permutationCache = Array.from({length:7}, (_,n) => permutations(n));
const maps = permutationCache.map((ps,n) =>
  ps.map(p => pairs(n).map(([a,b]) => 1 << edgeIndex(p[a],p[b]))));

function relabel(mask, map) {
  let result = 0;
  while (mask) {
    const bit = mask & -mask;
    result |= map[31-Math.clz32(bit)];
    mask ^= bit;
  }
  return result;
}

function canonical(mask, n) {
  return maps[n].reduce((best,p) => Math.min(best, relabel(mask,p)), mask);
}

function subsets(n, k) {
  const result = [];
  function extend(chosen, start) {
    if (chosen.length === k) {
      result.push(chosen);
      return;
    }
    for (let i = start; i < n; i++) extend([...chosen,i], i+1);
  }
  extend([],0);
  return result;
}

function induced(mask, vertices) {
  return pairs(vertices.length).reduce((result,[a,b],i) =>
    result | (Number(adjacent(mask,vertices[a],vertices[b])) << i), 0);
}

function completionProblem(n, mask) {
  const triples = [];
  for (let c = 2; c < n; c++) for (let b = 1; b < c; b++) {
    for (let a = 0; a < b; a++) triples.push([a,b,c]);
  }
  const ids = new Map(triples.map((t,i) => [t.join(","),i]));
  const clauses = [];
  const origins = [];
  const free = [];
  let fixed = 0;
  triples.forEach(([a,b,c],i) => {
    const count = Number(adjacent(mask,a,b)) + Number(adjacent(mask,a,c)) +
      Number(adjacent(mask,b,c));
    if (count === 2) free.push(i);
    else {
      clauses.push([count === 1 ? i+1 : -(i+1)]);
      origins.push({pivot_triple:[a,b,c], link_edges:count});
      if (count === 1) fixed |= 1 << i;
    }
  });
  const quartets = subsets(n,4).map(vertices => {
    const faces = vertices.map(v => ids.get(vertices.filter(w => w !== v).join(",")));
    // faces are indexed by the omitted vertex.
    for (let rule = -1; rule < 4; rule++) {
      clauses.push(faces.map((v,i) => (rule < 0 || rule === i) ? -(v+1) : v+1));
      origins.push({quartet:vertices, forbidden_rule:rule});
    }
    return faces;
  });
  return {triples, quartets, clauses, origins, free, fixed};
}

// Independent symbolic clause elimination checks the full completion count.
function countByClauses(input, variables) {
  let clauses = input;
  let remaining = variables;
  function eliminate(rows, literal) {
    return rows.filter(c => !c.includes(literal)).map(c => c.filter(v => v !== -literal));
  }
  for (;;) {
    if (clauses.some(c => c.length === 0)) return 0;
    const unit = clauses.find(c => c.length === 1);
    if (!unit) break;
    clauses = eliminate(clauses,unit[0]);
    remaining--;
  }
  if (clauses.length === 0) return 2 ** remaining;
  const shortest = clauses.reduce((best,c) => c.length < best.length ? c : best,clauses[0]);
  const literal = shortest[0];
  return countByClauses(eliminate(clauses,literal),remaining-1) +
    countByClauses(eliminate(clauses,-literal),remaining-1);
}

function enumerateCompletions(n, mask) {
  const problem = completionProblem(n,mask);
  let count = 0;
  let first = null;
  const assignments = 1 << problem.free.length;
  for (let code = 0; code < assignments; code++) {
    let selected = problem.fixed;
    problem.free.forEach((v,i) => { if ((code >> i) & 1) selected |= 1 << v; });
    const legal = problem.quartets.every(faces => {
      const weight = faces.reduce((sum,v) => sum + ((selected >> v) & 1),0);
      return weight !== 1 && weight !== 4;
    });
    if (!legal) continue;
    count++;
    if (first === null) first = selected;
  }
  requireTrue(countByClauses(problem.clauses,problem.triples.length) === count,
    "independent clause count differs from exhaustive assignments");
  let witness = null;
  if (first !== null) {
    const edges = pairs(n).filter(([a,b]) => adjacent(mask,a,b)).map(([a,b]) => [0,a+1,b+1]);
    problem.triples.forEach((t,i) => {
      if ((first >> i) & 1) edges.push(t.map(v => v+1));
    });
    witness = {vertices:n+1, pivot:0, edges};
    verifyWitness(n,mask,witness);
  }
  return {count, assignments, witness};
}

function verifyWitness(n, mask, witness) {
  requireTrue(witness.vertices === n+1 && witness.pivot === 0, "wrong witness slots");
  const edges = new Set();
  for (const t of witness.edges) {
    requireTrue(t.length === 3 && t.every(v => Number.isInteger(v) && v >= 0 && v <= n) &&
      t[0] < t[1] && t[1] < t[2], "malformed hyperedge");
    const key = t.join(",");
    requireTrue(!edges.has(key), "duplicate hyperedge");
    edges.add(key);
  }
  const histogram = Array(5).fill(0);
  for (const q of subsets(n+1,4)) {
    const weight = q.filter(v => edges.has(q.filter(w => w !== v).join(","))).length;
    requireTrue(weight !== 1 && weight !== 4, "unclean host witness");
    histogram[weight]++;
  }
  for (const [a,b] of pairs(n)) {
    requireTrue(edges.has([0,a+1,b+1].join(",")) === adjacent(mask,a,b), "wrong pivot link");
  }
  return histogram;
}

function refute(n, mask) {
  const problem = completionProblem(n,mask);
  function search(parent) {
    const assignment = new Map(parent);
    const units = [];
    let again = true;
    while (again) {
      again = false;
      for (const [index,clause] of problem.clauses.entries()) {
        if (clause.some(l => assignment.get(Math.abs(l)) === (l > 0))) continue;
        const live = clause.filter(l => !assignment.has(Math.abs(l)));
        if (!live.length) return {units, conflict:index};
        if (live.length === 1) {
          units.push([index,live[0]]);
          assignment.set(Math.abs(live[0]), live[0] > 0);
          again = true;
        }
      }
    }
    const score = Array(problem.triples.length+1).fill(0);
    for (const clause of problem.clauses) {
      if (clause.some(l => assignment.get(Math.abs(l)) === (l > 0))) continue;
      const live = clause.filter(l => !assignment.has(Math.abs(l)));
      for (const literal of live) score[Math.abs(literal)] += Math.pow(0.1, live.length-2);
    }
    let split = 0;
    for (let i = 1; i < score.length; i++) {
      if (!assignment.has(i) && (!split || score[i] > score[split])) split = i;
    }
    requireTrue(split !== 0, "attempted refutation of a satisfiable graph");
    const yes = new Map(assignment);
    const no = new Map(assignment);
    yes.set(split,true);
    no.set(split,false);
    return {units, split, yes:search(yes), no:search(no)};
  }
  const tree = search(new Map());
  verifyRefutation(problem,tree);
  return {variables:problem.triples.length, clauses:problem.clauses.length, tree};
}

function verifyRefutation(problem, tree) {
  function verify(node, parent) {
    const holds = new Set(parent);
    for (const [index,literal] of node.units) {
      const clause = problem.clauses[index];
      requireTrue(clause && clause.includes(literal) &&
        clause.every(x => x === literal || holds.has(-x)) && !holds.has(-literal),
        "invalid unit propagation");
      holds.add(literal);
    }
    if (Object.hasOwn(node,"conflict")) {
      const clause = problem.clauses[node.conflict];
      requireTrue(clause && clause.every(x => holds.has(-x)), "unproved conflict");
      return;
    }
    const v = node.split;
    requireTrue(Number.isInteger(v) && v > 0 && v <= problem.triples.length &&
      !holds.has(v) && !holds.has(-v), "invalid split");
    verify(node.yes, new Set([...holds,v]));
    verify(node.no, new Set([...holds,-v]));
  }
  verify(tree,new Set());
}

function obstructionEmbedding(mask, n, obstruction) {
  for (const chosen of subsets(n,obstruction.vertices)) {
    const subgraph = induced(mask,chosen);
    if (canonical(subgraph,chosen.length) !== obstruction.mask) continue;
    for (const p of permutationCache[chosen.length]) {
      const embedding = Array.from({length:chosen.length},(_,v) => chosen[p.indexOf(v)]);
      if (pairs(chosen.length).every(([a,b]) =>
          adjacent(obstruction.mask,a,b) === adjacent(mask,embedding[a],embedding[b]))) return embedding;
    }
  }
  return null;
}

function makeReport() {
  const levels = [];
  const minimal = [];
  for (let n = 0; n <= 6; n++) {
    const candidates = new Set();
    if (n === 0) candidates.add(0);
    else {
      for (const old of levels[n-1].records) {
        for (let neighborhood = 0; neighborhood < (1 << (n-1)); neighborhood++) {
          candidates.add(canonical(old.mask | (neighborhood << ((n-1)*(n-2)/2)),n));
        }
      }
    }
    const covered = new Set();
    const records = [];
    let assignmentCount = 0;
    for (const mask of Array.from(candidates).sort((a,b) => a-b)) {
      const orbit = new Set(maps[n].map(p => relabel(mask,p)));
      for (const labeled of orbit) {
        requireTrue(!covered.has(labeled), "overlapping permutation orbits");
        covered.add(labeled);
      }
      const result = enumerateCompletions(n,mask);
      assignmentCount += result.assignments;
      const record = {mask, orbit:orbit.size, completions:result.count, witness:result.witness};
      if (result.count === 0) {
        const deletionsRealizable = subsets(n,n-1).every(s =>
          levels[n-1].records.find(r => r.mask === canonical(induced(mask,s),n-1)).completions > 0);
        if (deletionsRealizable) {
          minimal.push({vertices:n,mask,edges:pairs(n).filter(([a,b]) => adjacent(mask,a,b)),
            refutation:refute(n,mask)});
        }
        const obstruction = minimal.find(o => obstructionEmbedding(mask,n,o));
        requireTrue(obstruction, "missing induced obstruction");
        record.obstruction = {vertices:obstruction.vertices,mask:obstruction.mask,
          embedding:obstructionEmbedding(mask,n,obstruction)};
      }
      records.push(record);
    }
    requireTrue(covered.size === 2 ** (n*(n-1)/2), "incomplete labeled-graph coverage");
    levels.push({vertices:n, labeled_graphs:covered.size, classes:records.length,
      accepted_classes:records.filter(r => r.completions > 0).length,
      accepted_labeled_links:records.filter(r => r.completions > 0).reduce((s,r) => s+r.orbit,0),
      free_assignments_checked:assignmentCount,
      labeled_clean_hosts:records.reduce((s,r) => s+r.orbit*r.completions,0), records});
  }
  return {schema:1, scope:"All simple loopless pivot links on zero through six vertices",
    bit_order:"bit b*(b-1)/2+a corresponds to edge {a,b}, with a<b",
    host_labels:"pivot 0; link vertex i becomes host vertex i+1",
    levels, minimal_obstructions:minimal};
}

function formatReport(report) {
  return JSON.stringify(report,null,2).replace(
    /\[\s+(-?\d+(?:,\s+-?\d+)*)\s+\]/g,
    (_, values) => "[" + values.replace(/\s+/g," ") + "]") + "\n";
}

function main() {
  const fs = require("node:fs");
  const crypto = require("node:crypto");
  const mode = process.argv[2];
  const path = process.argv[3];
  requireTrue(["--check","--write"].includes(mode) && path, "expected --check/--write and JSON path");
  const report = makeReport();
  const text = formatReport(report);
  if (mode === "--write") fs.writeFileSync(path,text);
  else requireTrue(fs.readFileSync(path,"utf8") === text, "saved census differs from exact replay");
  console.log(JSON.stringify({
    levels:report.levels.map(({records,...summary}) => summary),
    minimal:report.minimal_obstructions.map(({refutation,...graph}) => graph),
    sha256:crypto.createHash("sha256").update(text).digest("hex")
  },null,2));
}

if (require.main === module) main();
