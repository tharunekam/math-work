"use strict";

// Build the Lean refutation from its independently replayable decision tree.
// Run from the problem directory:
// node verification/generate_clean_four.js --check
// node verification/generate_clean_four.js --write
function buildProblem() {
  const triples = [], origins = [], formula = [], index = new Map();
  const key = (i,j,k) => 121*i + 11*j + k;
  for (let i = 0; i < 11; i++) for (let j = i+1; j < 11; j++) {
    for (let k = j+1; k < 11; k++) {
      triples.push([i,j,k]);
      index.set(key(i,j,k), triples.length);
    }
  }
  const masks = [3,5,6,9,10,12];
  for (const [row,mask] of masks.entries()) {
    for (let col = 0; col < 4; col++) {
      const id = index.get(key(0,col+1,row+5));
      formula.push([(mask & (1 << col)) ? id : -id]);
      origins.push(".trace " + col + " " + row);
    }
  }
  for (let a = 0; a < 11; a++) for (let b = a+1; b < 11; b++) {
    for (let c = b+1; c < 11; c++) for (let d = c+1; d < 11; d++) {
      const faces = [key(a,b,c), key(a,b,d), key(a,c,d), key(b,c,d)].map(v => index.get(v));
      for (let rule = 0; rule < 5; rule++) {
        formula.push(faces.map((v,i) => (rule === 0 || rule === i+1) ? -v : v));
        origins.push([".quartet",a,b,c,d,rule].join(" "));
      }
    }
  }
  return {triples, origins, formula, key};
}

function verifyAndGenerate(tree) {
  const {triples, origins, formula, key} = buildProblem();
  if (triples.length !== 165 || formula.length !== 1674) throw new Error("Wrong slot incidence");
  const seen = new Set();
  const stats = {splits:0, units:0, conflicts:0};
  function verify(node, parent) {
    const assumptions = new Set(parent);
    for (const [ci, lit] of node.units) {
      const c = formula[ci];
      if (!c || !c.includes(lit) || !c.every(x => x === lit || assumptions.has(-x)) ||
          assumptions.has(-lit)) throw new Error("Invalid propagation at clause " + ci);
      seen.add(ci);
      assumptions.add(lit);
      stats.units++;
    }
    if (Object.hasOwn(node, "conflict")) {
      const c = formula[node.conflict];
      if (!c || !c.every(x => assumptions.has(-x))) throw new Error("Invalid conflict");
      seen.add(node.conflict);
      stats.conflicts++;
      return;
    }
    const x = node.split;
    if (!Number.isInteger(x) || x < 1 || x > 165 || assumptions.has(x) || assumptions.has(-x))
      throw new Error("Invalid split variable");
    stats.splits++;
    verify(node.yes, new Set([...assumptions,x]));
    verify(node.no, new Set([...assumptions,-x]));
  }
  verify(tree, new Set());

  const used = [...seen].sort((a,b) => a-b);
  const compact = new Map(used.map((v,i) => [v,i]));
  const lines = ["import W390CleanFourCNF", "",
    "/-! Generated from the checked unit and split certificate on eleven indexed vertices. -/",
    "", "namespace W390CleanFour", "", "open W390CNF", "",
    "private def origins : Array Origin := #["];
  used.forEach((ci,i) => lines.push("  " + origins[ci] + (i+1 === used.length ? "]" : ",")));
  lines.push("");
  let count = 0;
  function term(n) {
    let termText;
    if (Object.hasOwn(n, "conflict")) termText = ".conflict " + compact.get(n.conflict);
    else {
      const yes = term(n.yes), no = term(n.no);
      termText = ".split " + key(...triples[n.split-1]) + " " + yes + " " + no;
    }
    const name = "node" + count++;
    lines.push("private def " + name + " : Cert :=");
    for (const [ci,lit] of n.units) {
      lines.push("  .unit " + compact.get(ci) + " (" + key(...triples[Math.abs(lit)-1]) +
                 ", " + (lit > 0) + ") (");
    }
    lines.push("  " + termText + ")".repeat(n.units.length), "");
    return name;
  }
  const root = term(tree);
  lines.push("set_option maxRecDepth 100000 in", "set_option maxHeartbeats 12000000 in",
    "private theorem accepted : check (origins.map clause) " + root + " [] = true := by",
    "  decide +kernel", "",
    "/-- Six pair traces on four columns contradict the clean quartet law. -/",
    "theorem impossible (b : Bits) (clean : AllLegal b) (pairs : HasPairs b) : False :=",
    "  unsat_of_check (origins.map clause) " + root + " accepted (assignment b) (models b clean pairs origins)",
    "", "end W390CleanFour", "");
  return {source:lines.join("\n"), stats:{...stats, selected_clauses:used.length,
          quartets_used:new Set(used.filter(v=>v>=24).map(v=>Math.floor((v-24)/5))).size}};
}

function verifyHost(host) {
  const edgeSet = new Set(host.edges.map(e => {
    if (e.length !== 3 || e.some((v,i) => !Number.isInteger(v) || v<0 || v>=8 || (i && v<=e[i-1])))
      throw new Error("Invalid witness edge");
    return e.join(",");
  }));
  if (edgeSet.size !== 33 || host.edges.length !== 33) throw new Error("Wrong witness size");
  const edge = (i,j,k) => edgeSet.has([i,j,k].sort((a,b)=>a-b).join(","));
  const counts = [0,0,0,0,0];
  for (let a=0; a<8; a++) for (let b=a+1; b<8; b++)
    for (let c=b+1; c<8; c++) for (let d=c+1; d<8; d++) {
      counts[Number(edge(a,b,c))+Number(edge(a,b,d))+Number(edge(a,c,d))+Number(edge(b,c,d))]++;
    }
  const traces = Array.from({length:8}, (_,x) =>
    host.columns.reduce((s,c,i) => s + (Number(edge(host.pivot,x,c)) << i), 0));
  if (host.pivot !== 0 || String(host.columns) !== "6,5,3" || String(counts) !== "5,0,30,35,0" ||
      traces.some((mask,i) => mask !== i)) throw new Error("Invalid clean or shattered witness");
  return {edges:edgeSet.size, quartets:counts, traces};
}

function replayLean(source) {
  const lines = source.split("\n"), origins = [], nodes = [];
  const masks = ["1100","1010","0110","1001","0101","0011"];
  // A literal is the signed radix-eleven coordinate plus one, so both truth values are distinct.
  const lit = (i,j,k,bit) => (1+121*i+11*j+k) * (bit ? 1 : -1);
  for (const line of lines) {
    let m = /^  \.trace (\d+) (\d+)[,\]]$/.exec(line);
    if (m) {
      const c=Number(m[1]), r=Number(m[2]);
      origins.push([lit(0,c+1,r+5,masks[r][c]==="1")]);
      continue;
    }
    m = /^  \.quartet (\d+) (\d+) (\d+) (\d+) (\d+)[,\]]$/.exec(line);
    if (m) {
      const [a,b,c,d,r]=m.slice(1).map(Number);
      const faces=[[a,b,c],[a,b,d],[a,c,d],[b,c,d]];
      origins.push(faces.map((t,i)=>lit(...t,r!==0 && r!==i+1)));
      continue;
    }
    m = /^private def node(\d+) : Cert :=$/.exec(line);
    if (m) {
      if (Number(m[1])!==nodes.length) throw new Error("Out-of-order Lean node");
      nodes.push({units:[]});
      continue;
    }
    m = /^  \.unit (\d+) \((\d+), (true|false)\) \($/.exec(line);
    if (m) nodes[nodes.length-1].units.push([Number(m[1]), (Number(m[2])+1)*(m[3]==="true"?1:-1)]);
    m = /^  \.conflict (\d+)\)*$/.exec(line);
    if (m) nodes[nodes.length-1].conflict=Number(m[1]);
    m = /^  \.split (\d+) node(\d+) node(\d+)\)*$/.exec(line);
    if (m) nodes[nodes.length-1].split=m.slice(1).map(Number);
  }
  const root = /^private theorem accepted : check \(origins.map clause\) node(\d+) \[\] = true := by$/m.exec(source);
  const visited = new Set();
  function verify(index, parent) {
    if (!nodes[index] || visited.has(index)) throw new Error("Missing or reused Lean decision node");
    visited.add(index);
    const n=nodes[index], held=new Set(parent);
    for (const [ci,l] of n.units) {
      if (!origins[ci]?.includes(l) || origins[ci].some(x=>x!==l && !held.has(-x)) || held.has(-l))
        throw new Error("Lean unit does not follow from its actual origin");
      held.add(l);
    }
    if (Object.hasOwn(n,"conflict")) {
      if (!origins[n.conflict] || origins[n.conflict].some(x=>!held.has(-x))) throw new Error("Open Lean conflict");
    } else {
      const [key,yes,no]=n.split, v=key+1;
      if (yes>=index || no>=index || held.has(v) || held.has(-v)) throw new Error("Invalid Lean decision");
      verify(yes,new Set([...held,v]));
      verify(no,new Set([...held,-v]));
    }
  }
  if (!root) throw new Error("Missing Lean acceptance theorem");
  verify(Number(root[1]),new Set());
  if (visited.size!==nodes.length) throw new Error("Unexpected unreachable Lean certificate");
  return {clauses:origins.length, nodes:nodes.length};
}

function checkControls(tree, host, source) {
  function rejected(test) {
    try { test(); } catch { return true; }
    throw new Error("A corrupted certificate passed verification");
  }
  const badUnit = structuredClone(tree);
  badUnit.units[0][1] *= -1;
  const badSplit = {...tree, split:0};
  const badLeaf = structuredClone(tree);
  let leaf = badLeaf;
  while (leaf.yes) leaf=leaf.yes;
  leaf.conflict = 99999;
  return {
    unit:rejected(() => verifyAndGenerate(badUnit)),
    split:rejected(() => verifyAndGenerate(badSplit)),
    conflict:rejected(() => verifyAndGenerate(badLeaf)),
    host:rejected(() => verifyHost({...host,edges:host.edges.slice(1)})),
    emitted_origin:rejected(() => replayLean(source.replace("  .trace 0 0,", "  .trace 1 0,"))),
    emitted_unit:rejected(() => replayLean(source.replace(/  \.unit (\d+) \((\d+), true\)/, "  .unit $1 ($2, false)"))),
    emitted_conflict:rejected(() => replayLean(source.replace(/  \.conflict \d+/, "  .conflict 9000")))
  };
}

function main() {
  const fs = require("node:fs"), crypto = require("node:crypto");
  const mode = process.argv[2];
  if (!["--check","--write"].includes(mode)) throw new Error("Expected --check or --write");
  const tree = JSON.parse(fs.readFileSync("verification/clean-four-refutation.json", "utf8"));
  const host = JSON.parse(fs.readFileSync("verification/clean-three-witness.json", "utf8"));
  const {source,stats} = verifyAndGenerate(tree);
  const file = "W390CleanFourCertificate.lean";
  if (mode === "--write") fs.writeFileSync(file, source);
  else if (fs.readFileSync(file,"utf8") !== source) throw new Error("Lean certificate differs");
  console.log(JSON.stringify({certificate:stats, emitted_lean:replayLean(source), lower_example:verifyHost(host),
    controls:checkControls(tree,host,source),
    lean_sha256:crypto.createHash("sha256").update(source).digest("hex")},null,2));
}
if (require.main === module) main();
