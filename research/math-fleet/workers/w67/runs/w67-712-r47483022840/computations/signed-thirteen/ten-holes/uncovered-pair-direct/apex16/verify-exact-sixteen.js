"use strict";
const fs = require("node:fs");
const path = require("node:path");
const zlib = require("node:zlib");
const crypto = require("node:crypto");
const assert = require("node:assert/strict");
const {seedApex, growApex, canonicalTwinParent, verifyFamily} = require("./verify-sharp-upper.js");
const {noIndependentFour} = require("./verify-independence-three.js");
function popcount(x) {
  let count = 0;
  while (x) {x &= x - 1; count++;}
  return count;
}
function packMarked(parent){
 const {n,link,core}=parent;const ed=new Set(core);let w=0n,pos=0;for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)for(let c=b+1;c<n;c++,pos++)if(ed.has(1<<a|1<<b|1<<c))w|=1n<<BigInt(pos);
 for(let a=0;a<n;a++)for(let b=a+1;b<n;b++,pos++)if(link[a]>>b&1)w|=1n<<BigInt(pos);
 return w.toString(16).padStart(Math.ceil(pos/4),"0");
}
// Restore the deleted core vertex whose full degree is minimum. Among all
// such vertices, choose one of greatest degree in the common endpoint link.
function restore(parents, target, ordinaryBound, endpointDegrees) {
  const survivors = new Map();
  let linkChoices = 0, nodes = 0, labelled = 0;
  for (const parent of parents) {
    const {n, core, link} = parent;
    const vertices = Array.from({length: n}, (_, i) => i);
    const all = (1 << n) - 1;
    const linkDegrees = link.map(popcount);
    const oldEndpoint = linkDegrees.reduce((a, b) => a + b, 0) / 2;
    const base = core.length + 2 * oldEndpoint;
    const minimumDegree = target - base;
    const oldDegrees = vertices.map(i =>
      2 * linkDegrees[i] + core.filter(t => (t >> i) & 1).length);
    const blockedThird = vertices.map(() => vertices.map(() => 0));
    for (const triple of core) {
      const points = vertices.filter(i => (triple >> i) & 1);
      for (const i of points) for (const j of points) {
        if (i !== j) blockedThird[i][j] |= triple ^ (1 << i) ^ (1 << j);
      }
    }
    const independentTriples = [];
    for (const i of vertices) for (let j = i + 1; j < n; j++) {
      if ((link[i] >> j) & 1) continue;
      for (let k = j + 1; k < n; k++) {
        if (!(((link[i] | link[j]) >> k) & 1))
          independentTriples.push((1 << i) | (1 << j) | (1 << k));
      }
    }
    for (let neighbors = 0; neighbors <= all; neighbors++) {
      const restoredLinkDegree = popcount(neighbors);
      const endpointDegree = oldEndpoint + restoredLinkDegree;
      const requiredPairs = minimumDegree - 2 * restoredLinkDegree;
      const excess = (n + 1) * base - (n - 2) * target - 2 * endpointDegree;
      if (requiredPairs < 0 || requiredPairs > n * (n - 1) / 2 || excess < 0) continue;
      if (target - endpointDegree > ordinaryBound) continue;
      if (endpointDegrees && !endpointDegrees.includes(endpointDegree)) continue;
      if (independentTriples.some(t => (neighbors & t) === 0)) continue;
      const newNeighbor = i => (neighbors >> i) & 1;
      const before = vertices.map(i => oldDegrees[i] + 2 * newNeighbor(i));
      const low = vertices.map(i => minimumDegree - before[i] +
        Number(linkDegrees[i] + newNeighbor(i) > restoredLinkDegree));
      const high = vertices.map(i => minimumDegree + excess - before[i]);
      const available = vertices.map(i =>
        (all ^ (1 << i)) & ~(newNeighbor(i) ? neighbors & link[i] : 0));
      linkChoices++;
      visit(all, available, low, high, requiredPairs, vertices.map(() => 0));

      // Each row picks all incident pairs to vertices remaining after it.
      // A completed triangle in these pairs is forbidden for every old core triple.
      function visit(remaining, possible, lower, upper, pairsLeft, rows) {
        nodes++;
        if (!remaining) {
          if (pairsLeft !== 0) return;
          const nextCore = [...core];
          for (const i of vertices) for (let j = i + 1; j < n; j++) {
            if ((rows[i] >> j) & 1) nextCore.push((1 << n) | (1 << i) | (1 << j));
          }
          const nextLink = vertices.map(i => link[i] | (newNeighbor(i) << n));
          nextLink.push(neighbors);
          const candidate = {n: n + 1, core: nextCore.sort((a, b) => a - b), link: nextLink};
          verifyFamily(candidate, target);
          if (!noIndependentFour(nextLink)) throw Error("Invalid common link");
          const {key, ...canonical} = canonicalTwinParent(candidate);
          survivors.set(key, canonical);
          labelled++;
          return;
        }
        let pivot = -1, score = Infinity, lowerSum = 0, upperSum = 0;
        for (const i of vertices) {
          if (!((remaining >> i) & 1)) continue;
          const choices = popcount(possible[i] & remaining);
          const lo = Math.max(0, lower[i]), hi = Math.min(choices, upper[i], pairsLeft);
          if (lo > hi) return;
          lowerSum += lo;
          upperSum += hi;
          const width = (hi - lo) * 6 + Math.min(hi, choices - lo) * 3 + choices;
          if (width < score) {pivot = i; score = width;}
        }
        if (lowerSum > 2 * pairsLeft || upperSum < 2 * pairsLeft) return;
        const choices = possible[pivot] & remaining;
        for (let subset = choices; ; subset = (subset - 1) & choices) {
          const degree = popcount(subset);
          if (degree >= lower[pivot] && degree <= upper[pivot] && degree <= pairsLeft) {
            const nextPossible = possible.slice(), nextLow = lower.slice();
            const nextHigh = upper.slice(), nextRows = rows.slice();
            nextRows[pivot] |= subset;
            for (const j of vertices) {
              if (!((subset >> j) & 1)) continue;
              nextRows[j] |= 1 << pivot;
              nextLow[j]--;
              nextHigh[j]--;
              nextPossible[j] &= ~(blockedThird[pivot][j] & subset);
            }
            visit(remaining ^ (1 << pivot), nextPossible, nextLow, nextHigh, pairsLeft - degree, nextRows);
          }
          if (subset === 0) break;
        }
      }
    }
  }
  return {parents: parents.length, linkChoices, nodes, labelled, types: [...survivors.values()]};
}

function cyclicClone(parts) {
  const n = parts.reduce((a,b) => a+b);
  const classes = parts.flatMap((size, index) => Array(size).fill(index));
  const triples = [];
  const degrees = Array(n).fill(0);
  for (let a = 0; a < n; a++) for (let b = a + 1; b < n; b++) for (let c = b + 1; c < n; c++) {
    const vertices = [a,b,c], colours = [0,0,0];
    for (const v of vertices) colours[classes[v]]++;
    const present = colours.every(x => x === 1) ||
      colours.some((count,i) => count === 2 && colours[(i+1)%3] === 1);
    if (present) {
      triples.push(vertices);
      for (const v of vertices) degrees[v]++;
    }
  }
  const twin = degrees.indexOf(Math.max(...degrees));
  const remap = v => v < twin ? v : v - 1;
  const core = [], link = Array(n-1).fill(0);
  for (const edge of triples) {
    if (!edge.includes(twin)) {
      core.push(edge.reduce((mask,v) => mask | (1 << remap(v)),0));
      continue;
    }
    const [a,b] = edge.filter(v => v !== twin).map(remap);
    link[a] |= 1 << b;
    link[b] |= 1 << a;
  }
  const family = {n:n-1,core,link};
  verifyFamily(family, triples.length + degrees[twin]);
  return {parts, original:triples.length, twin, degree:degrees[twin], size:triples.length+degrees[twin]};
}
function unique(families) {
  return [...new Map(families.map(family => [packMarked(family), family])).values()];
}
function describe(families) {
  const data = Buffer.from(families.map(packMarked).sort().join("\n") + "\n");
  const rosterGitBlob = crypto.createHash("sha1").update("blob " + data.length + "\0").update(data).digest("hex");
  return {types: families.length, rosterGitBlob};
}
function replay() {
  // The hybrid checker verifies the edge-97 input words and both exceptional regular lifts.
  // Supply --rebuild97 to check their complete generation as well.
  require("./hybrid/verify.js");
  const local = name => path.join(__dirname,name);
  const json = name => JSON.parse(fs.readFileSync(local(name),"utf8"));
  const codes = fs.readFileSync(local("../records.tsv"),"utf8").trim().split("\n").map(row => Number(row.split("\t")[0]));
  const start = edges => seedApex(codes, edges, noIndependentFour).types;
  const grow = (parents, edges, previousMarked, previousOrdinary) =>
    growApex(parents, edges, previousMarked, previousOrdinary, noIndependentFour).types;
  const a72 = start(72), a71 = start(71);
  const b99 = grow(a72,99,72,75), b98 = grow([...a71,...a72],98,72,75);
  const c132 = grow(b99,132,99,102), c131 = grow([...b98,...b99],131,99,102);
  const high130 = restore([...b98,...b99],130,102).types;
  const low130 = json("hybrid/receipt.json").fallback130.regular30.roster;
  const c130 = unique([...high130,...low130]);

  const ordinary12 = JSON.parse(zlib.gunzipSync(fs.readFileSync(local("../../parents/zip12.json.gz"))).toString("utf8"));
  assert(ordinary12.s12e136.length > 0);
  for (const w of ordinary12.s12e136) {
    const degree = Array(12).fill(0);
    let p = 0;
    for (let a = 0; a < 12; a++) for (let b = a + 1; b < 12; b++) for (let c = b + 1; c < 12; c++) {
      if (w[p++] === "1") {degree[a]++; degree[b]++; degree[c]++;}
    }
    assert.equal(w.length,p);
    assert(degree.every(d => d === 34));
  }
  const high169 = restore([...c131,...c132],169,136).types;
  const low169 = restore(c130,169,136).types;
  const d169 = unique([...high169,...low169]);
  const d170 = grow([...c131,...c132],170,132,136);
  const high215 = grow(d170,215,170,174);
  const low215 = restore(d169,215,174,[41,42,43,44,45,46]).types;
  const e215 = unique([...high215,...low215]);
  const f269 = restore(e215,269,220,[51,52]).types;
  assert.equal(f269.length,0);
  assert(13*331 > 14*268 + 2*275);
  const ranges = [[5,5,5],[5,5,6],[5,6,6]].map(cyclicClone);
  assert.equal(ranges[0].size,330);
  assert.equal(Math.floor((15*330 + 2*335)/14),401);
  assert.equal(Math.floor((16*401 + 2*405)/15),481);
  return {stages:Object.fromEntries(Object.entries({high130,low130,c130,high169,low169,d169,d170,high215,low215,e215,f269}).map(([k,v]) => [k,describe(v)])),lower:ranges,marked16:330,marked17:[400,401],marked18:[480,481]};
}
if (require.main === module) {
  const output = replay();
  assert.deepEqual(output,JSON.parse(fs.readFileSync(path.join(__dirname,"exact-sixteen.json"),"utf8")));
  console.log(JSON.stringify(output));
}
module.exports = {restore,replay};
