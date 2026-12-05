#!/usr/bin/env node
"use strict";

const assert = require("node:assert/strict");
const fs = require("node:fs");
const path = require("node:path");
const { makeManyPhysicalWitness } = require("../verify-eight-cap.cjs");

const root = 12;
const localPoints = Array.from({length: 13}, (_, i) => i);
const pair = (a, b) => 13 * Math.min(a,b) + Math.max(a,b);

function putLine(third, [a,b,c]) {
  third[13*a+b] = third[13*b+a] = c;
  third[13*b+c] = third[13*c+b] = a;
  third[13*c+a] = third[13*a+c] = b;
}

function describePlane(lines) {
  const third = new Uint8Array(169);
  for (const line of lines) putLine(third, line);
  const splitDegree = new Uint8Array(13);
  const splitCounts = [];
  const profile = [0,0,0,0];

  for (const line of lines) {
    let splits = 0;
    for (let i=0; i<3; i++) {
      const a = line[i], b = line[(i+1)%3], c = line[(i+2)%3];
      for (const x of localPoints) {
        if (x===a || x===b || x===c) continue;
        const y = third[13*b + third[13*a + x]];
        if (third[13*b + third[13*a + y]] === x) {
          splits++;
          splitDegree[a]++;
          splitDegree[b]++;
          break;
        }
      }
    }
    profile[splits]++;
    splitCounts.push(splits);
  }

  const firstDegree = new Uint8Array(13);
  for (const [i,line] of lines.entries()) {
    if (splitCounts[i]%2 || line.every(v => splitDegree[v]===3)) {
      for (const v of line) firstDegree[v]++;
    }
  }

  const markedDegree = new Uint8Array(13);
  let marked = 0;
  for (const [i,line] of lines.entries()) {
    const signature = line.map(v => firstDegree[v]).sort((a,b) => a-b).join(",");
    const choose = profile[3]===13 ? splitCounts[i]===3 :
      signature==="0,2,5" || signature==="2,2,2" || signature==="3,3,5" ||
      (signature==="2,3,3" && splitCounts[i]===0);
    if (choose) {
      marked++;
      for (const v of line) markedDegree[v]++;
    }
  }
  assert.equal(marked,13);
  assert.ok(markedDegree.every(n => n===3));
  return profile.join(",");
}

// Fix the six lines through 12. The other 60 pairs, between different
// matched pairs on 0..11, must be covered once by 20 transversal triples.
function census() {
  const star = Array.from({length:6}, (_,i) => [root,2*i,2*i+1]);
  const outsidePairs = [], rows = [], cells = [];
  const owners = Array.from({length:169}, () => []);
  for (let a=0; a<12; a++) for (let b=a+1; b<12; b++) {
    if ((a>>1)===(b>>1)) continue;
    outsidePairs.push(pair(a,b));
    for (let c=b+1; c<12; c++) {
      if ((b>>1)===(c>>1)) continue;
      const i = rows.length, edges = [pair(a,b),pair(b,c),pair(a,c)];
      rows.push([a,b,c]);
      cells.push(edges);
      for (const e of edges) owners[e].push(i);
    }
  }
  assert.equal(outsidePairs.length,60);
  assert.equal(rows.length,160);
  const covered = new Uint8Array(169), unavailable = new Uint8Array(rows.length);
  const count = Int8Array.from(owners, list => list.length);
  const choice = [], trail = [], profiles = {};
  let nodes=0, total=0;

  function visit() {
    nodes++;
    if (choice.length===20) {
      total++;
      const key = describePlane(star.concat(choice.map(i => rows[i])));
      profiles[key] = (profiles[key] || 0)+1;
      return;
    }
    let best=-1, least=Infinity;
    for (const e of outsidePairs) {
      if (covered[e] || count[e]>=least) continue;
      best=e;
      least=count[e];
      if (least===0) return;
    }

    for (const i of owners[best]) {
      if (unavailable[i]) continue;
      const mark = trail.length;
      choice.push(i);
      for (const e of cells[i]) {
        covered[e]=1;
        for (const j of owners[e]) {
          if (unavailable[j]) continue;
          unavailable[j]=1;
          trail.push(j);
          for (const f of cells[j]) count[f]--;
        }
      }
      visit();
      for (const e of cells[i]) covered[e]=0;
      while (trail.length>mark) {
        const j=trail.pop();
        unavailable[j]=0;
        for (const f of cells[j]) count[f]++;
      }
      choice.pop();
    }
  }

  visit();
  assert.equal(total,115200);
  assert.equal(profiles["8,12,6,0"],99840);
  assert.equal(profiles["13,0,0,13"],15360);
  return {rootedLabelled:total, nodes, profiles, markedLinesPerPlane:13, markedLinesPerLocalPoint:3};
}

// The 13 full root planes through a ray determine every physical third
// point at either endpoint of that ray. Read the two involutions directly.
function witnessPair(planes, a, b) {
  const central=planes.find(P => P.flat().includes(a) && P.flat().includes(b));
  const excluded=new Set(central.flat());
  function involution(p) {
    const mate=new Int16Array(133).fill(-1);
    for (const P of planes) for (const L of P) if (L.includes(p)) {
      const [u,v]=L.filter(x => x!==p);
      assert.ok(mate[u]===-1 || mate[u]===v);
      mate[u]=v;
      mate[v]=u;
    }
    return mate;
  }
  const left=involution(a), right=involution(b), seen=new Set();
  const lengths=[];
  for (let x=0; x<133; x++) {
    if (excluded.has(x) || seen.has(x)) continue;
    let v=x, k=0;
    do {
      assert.ok(v>=0 && !excluded.has(v) && !seen.has(v));
      seen.add(v);
      v=(k%2===0 ? left : right)[v];
      k++;
    } while (v!==x);
    lengths.push(k);
  }
  assert.equal(seen.size,120);
  return lengths.sort((x,y) => x-y);
}

function auditWitness(relativePath, coreDirections) {
  const data=JSON.parse(fs.readFileSync(path.join(__dirname,relativePath),"utf8"));
  const {physical}=makeManyPhysicalWitness(data.rootBlocks,data.sections,data.negativeDirections);
  const roots=physical.slice(0,data.rootBlocks.length), pairs=[];
  for (let i=0; i<coreDirections.length; i++) {
    const d=coreDirections[i];
    assert.equal(data.rootBlocks.filter(B => B.includes(d)).length,13);
    for (let j=0; j<i; j++) for (let x=0; x<2; x++) for (let y=0; y<2; y++) {
      const a=1+2*coreDirections[j]+x, b=1+2*d+y;
      const lengths=witnessPair(roots,a,b);
      assert.ok(lengths.some(k => k!==4 && k!==6 && k!==10));
      pairs.push({a,b,lengths});
    }
  }
  return {rootPlanes:roots.length, exteriorPlanes:data.sections.length, pairs};
}

const result = {
  local: census(),
  fixedPhysicalTables: [
    auditWitness("../eight-cap-witness.json",[0,1,2,3]),
    auditWitness("../additional-exterior-planes/ten-planes.json",[2,3])
  ]
};
console.log(JSON.stringify(result,null,2));
