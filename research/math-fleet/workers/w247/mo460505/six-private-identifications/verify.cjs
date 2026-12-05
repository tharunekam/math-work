'use strict';

function check65(v, publishedLines) {
  function requireThat(condition, reason) {
    if (!condition) throw Error(reason);
  }
  const key = row => row.slice().sort((a, b) => a - b).join(',');
  const physical = n => n > 0 ? 2*n-1 : -2*n;
  const range = n => Array.from({length: n}, (_, i) => i);
  const histogram = xs => xs.reduce((h, n) => {h[n] = (h[n] || 0)+1; return h;}, {});
  function components(sections, central) {
    const adjacency = new Map();
    for (const section of sections) for (const templateRow of v.template) {
      const row = templateRow.map(i => Math.abs(section[i]));
      if (!row.includes(central)) continue;
      const [a, b] = row.filter(x => x !== central);
      requireThat(a !== b, 'three different directions on an external line');
      for (const [u, w] of [[a, b], [b, a]]) {
        if (!adjacency.has(u)) adjacency.set(u, new Set());
        adjacency.get(u).add(w);
      }
    }
    const seen = new Set(), result = [];
    for (const first of adjacency.keys()) {
      if (seen.has(first)) continue;
      const component = [first]; seen.add(first);
      for (let i=0; i<component.length; i++) for (const x of adjacency.get(component[i])) {
        if (!seen.has(x)) {seen.add(x); component.push(x);}
      }
      result.push(component);
    }
    return result;
  }
  requireThat(v.unpairedSections.length === 8 && v.signedSections.length === 8, 'eight sections');
  requireThat(new Set(v.unpairedSections.flat()).size === 71, '71 initial labels');
  const initialComponents = [];
  for (const central of [1,2,3]) {
    const parts = components(v.unpairedSections, central);
    const counts = histogram(parts.map(p => p.length));
    requireThat(counts[2]===24 && counts[3]===4 && counts[5]===2 && parts.length===30, 'initial components');
    requireThat(parts.filter(p => p.length===5).every(p => p.every(x => x <= 15)), 'both full groups use only fixed labels');
    initialComponents.push(counts);
  }
  const rayImage = new Map();
  for (let i=0; i<8; i++) {
    const A=v.unpairedSections[i], B=v.signedSections[i];
    requireThat(A.length===13 && B.length===13 && new Set(B.map(Math.abs)).size===13, 'external ray injectivity');
    for (let j=0; j<13; j++) {
      const a=A[j], b=Math.abs(B[j]);
      requireThat(!rayImage.has(a)||rayImage.get(a)===b, 'initial ray has one final label');
      rayImage.set(a,b);
    }
  }
  const privateEndpoint = new Map();
  for (let i=0; i<8; i++) for (let j=0; j<13; j++) {
    const label = v.unpairedSections[i][j];
    if (label <= 15) continue;
    requireThat(!privateEndpoint.has(label), 'one occurrence per private label');
    privateEndpoint.set(label, v.signedSections[i][j]);
  }
  for (const [a,b] of v.privatePairs) {
    requireThat(privateEndpoint.has(a) && privateEndpoint.get(a) === -privateEndpoint.get(b), 'opposite identified endpoints');
  }
  const pairs=[];
  for (const [a,b] of rayImage) for (const [c,d] of rayImage) if (a<c && b===d) pairs.push(key([a,c]));
  requireThat(pairs.length===6 && new Set(pairs.concat(v.privatePairs.map(key))).size===6, 'the six prescribed identifications');
  const projected=new Set(v.signedSections.flat().map(Math.abs));
  requireThat(projected.size===65 && [...projected].every(x=>x>=1 && x<=66),'65 projected directions');
  const blocks=v.rootBlocks;
  requireThat(blocks.length===36 && v.rootedTransverseLines.length===36 && new Set(blocks.map(key)).size===36,'36 distinct root planes');
  const directionPairs = new Set();
  for(const B of blocks) {
    requireThat(B.length===6 && new Set(B).size===6 && B.every(x=>x>=1&&x<=66),'six ray labels');
    for(let j=1;j<6;j++)for(let i=0;i<j;i++) {
      let k=key([B[i],B[j]]);requireThat(!directionPairs.has(k),'repeated root-direction pair');directionPairs.add(k);
    }
  }
  for(const central of [1,2,3]) {
    const pencil=blocks.filter(B=>B.includes(central));
    requireThat(pencil.length===13 && new Set(pencil.flat()).size===66,'all directions in central pencil');
  }
  const rootLine = d => [0,2*d-1,2*d];
  const physicalRows = new Map();
  function add(lines,checkPlane) {
    const pairs = new Set();
    for (const r of lines) {
      requireThat(new Set(r).size===3 && r.every(x=>Number.isInteger(x)&&x>=0&&x<133),'physical triple');
      for(let i=0;i<3;i++){const k=key([r[i],r[(i+1)%3]]);requireThat(!pairs.has(k),'linearity inside plane');pairs.add(k);}
      physicalRows.set(key(r),r);
    }
    if(checkPlane)requireThat(new Set(lines.flat()).size===13 && lines.length===26 && pairs.size===78,'complete Steiner plane');
  }
  for(let d=1;d<=66;d++)add([rootLine(d)],false);
  blocks.forEach((B,i)=>add(B.map(rootLine).concat(v.rootedTransverseLines[i]),true));
  for(const S of v.signedSections)add(v.template.map(r=>r.map(i=>physical(S[i]))),true);
  const lines=[...physicalRows.values()];
  const recorded = publishedLines.map(key);
  requireThat(new Set(recorded).size===lines.length && recorded.length===lines.length && recorded.every(r=>physicalRows.has(r)), 'published table agrees exactly');
  const t=new Int16Array(133*133).fill(-1),degree=Array(133).fill(0);
  for(const r of lines)for(let i=0;i<3;i++) {
    const [a,b,c]=[r[i],r[(i+1)%3],r[(i+2)%3]];const k=133*a+b;
    requireThat(t[k]===-1,'global pair uniqueness');t[k]=t[133*b+a]=c;degree[a]++;
  }
  const fullStars=range(133).filter(p=>degree[p]===66);
  requireThat(key(fullStars)==='0,1,2,3,4,5,6','seven full stars');
  const hull=v.overflowSeed.slice();
  for(let j=1;j<hull.length && hull.length<14;j++)for(let i=0;i<j && hull.length<14;i++){
    const q=t[133*hull[i]+hull[j]];if(q>=0 && !hull.includes(q))hull.push(q);
  }
  requireThat(hull.length===14,'fixed fillings have a 14-point hull');
  return {initial_pencil_components:initialComponents,private_identifications:pairs.length,used_external_directions:projected.size,root_blocks:blocks.length,root_pencils:[1,2,3],whole_planes:44,physical_lines:lines.length,covered_pairs:3*lines.length,complete_point_stars:fullStars,fixed_filling_overflow:{seed:v.overflowSeed,reached:hull}};
}

const fs = require('node:fs');
const path = require('node:path');
const read = name => JSON.parse(fs.readFileSync(path.join(__dirname, name), 'utf8'));
console.log(JSON.stringify(check65(read('witness.json'), read('lines.json')),null,2));
