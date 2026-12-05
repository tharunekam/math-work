import assert from 'node:assert/strict';
import {triples,predictedShapes,balancedCount} from './matchings.mjs';

const shapes=predictedShapes(), key=xs=>xs.join(',');
const shadowIndex=new Map(triples.map((r,i)=>[key(r),i]));
const pair=Array.from({length:12},()=>Array(12).fill(-1));
let numberOfPairs=0;
for(let a=0;a<12;a++) for(let b=a+1;b<12;b++)
  if((a>>1)!==(b>>1)) pair[a][b]=pair[b][a]=numberOfPairs++;
const options=Array.from({length:60},()=>[]);
const rows=[],edges=[],rowIndex=new Map(),shadow=[];
for(let a=0;a<12;a++) for(let b=a+1;b<12;b++) for(let c=b+1;c<12;c++) {
  const e=[pair[a][b],pair[a][c],pair[b][c]];
  if(e.some(i=>i<0)) continue;
  const id=rows.length,r=[a,b,c];
  rows.push(r);edges.push(e);rowIndex.set(key(r),id);
  shadow.push(shadowIndex.get(key(r.map(x=>x>>1))));
  for(const i of e) options[i].push(id);
}
const opposite=rows.map(r=>rowIndex.get(key(r.map(x=>x^1))));
const active=new Uint8Array(160).fill(1),occupied=new Uint8Array(60);
const available=Int16Array.from(options,xs=>xs.length),selected=new Uint8Array(160),solution=[];
const catalogue=new Map(),countByType={},acrossRoots={};
let leaves=0,nodes=0;

// Optional independent recomputation of the root profile at every point of each plane.
function rootProfile(lines) {
  const lineSet=new Set(lines.map(key)),profile=[];
  for(let root=0;root<13;root++) {
    const ray=new Int8Array(13).fill(-1),opposite=new Int8Array(13);
    let next=0;
    for(const r of lines) if(r.includes(root)) {
      const [a,b]=r.filter(x=>x!==root);
      ray[a]=ray[b]=next++;opposite[a]=b;opposite[b]=a;
    }
    const weights=new Map();
    let antipodes=0;
    for(const r of lines) if(!r.includes(root)) {
      const proj=key(r.map(a=>ray[a]).sort((a,b)=>a-b));
      weights.set(proj,(weights.get(proj)||0)+1);
      if(lineSet.has(key(r.map(a=>opposite[a]).sort((a,b)=>a-b)))) antipodes++;
    }
    profile.push([antipodes/2,[...weights.values()].filter(v=>v===2).length].join('/'));
  }
  return profile.sort().join(',');
}

function inspect() {
  leaves++;
  const weights=Array(20).fill(0),marks=[],singleton=Array(20).fill(null);
  for(const i of solution) {
    const j=shadow[i];
    weights[j]++;singleton[j]=rows[i];
    if(i<opposite[i]&&selected[opposite[i]]) marks.push(j);
  }
  const sig=weights.join(''),shape=shapes.get(sig);
  assert(shape);
  marks.sort((a,b)=>a-b);
  const tag=shape.kind+'/'+marks.length;
  countByType[tag]=(countByType[tag]||0)+1;
  // Normalize the six independent sign flips by the first singly realized triple through each ray.
  let switches=0;
  for(let ray=0;ray<6;ray++) {
    const i=triples.findIndex((t,j)=>weights[j]===1&&t.includes(ray));
    assert(i>=0);
    switches|=(singleton[i].find(x=>(x>>1)===ray)&1)<<ray;
  }
  const normalized=solution.map(i=>rowIndex.get(key(rows[i].map(x=>x^((switches>>(x>>1))&1)))))
    .sort((a,b)=>a-b).join('.');
  let entry=catalogue.get(sig);
  if(!entry) {entry={physical:0,orbits:new Set(),marks:new Map()};catalogue.set(sig,entry);}
  entry.physical++;entry.orbits.add(normalized);
  const markKey=marks.join('.');
  entry.marks.set(markKey,(entry.marks.get(markKey)||0)+1);
  if(marks.length===2) {
    const shared=triples[marks[0]].filter(x=>triples[marks[1]].includes(x));
    assert(shape.kind==='cyclic'&&shape.pairs.some(p=>key(p)===key(shared)));
  }
  if(process.argv.includes('--all-roots')) {
    const axial=Array.from({length:6},(_,i)=>[2*i,2*i+1,12]);
    const p=rootProfile(axial.concat(solution.map(i=>rows[i])));
    acrossRoots[p]=(acrossRoots[p]||0)+1;
  }
}
function search() {
  nodes++;
  if(solution.length===20) {inspect();return;}
  let chosen=-1,minimum=999;
  for(let i=0;i<60;i++) if(!occupied[i]&&available[i]<minimum) {chosen=i;minimum=available[i];}
  if(minimum===0) return;
  for(const r of options[chosen]) if(active[r]) {
    const removed=[];
    for(const e of edges[r]) {
      occupied[e]=1;
      for(const j of options[e]) if(active[j]) {
        active[j]=0;removed.push(j);
        for(const k of edges[j]) available[k]--;
      }
    }
    selected[r]=1;solution.push(r);search();solution.pop();selected[r]=0;
    for(const e of edges[r]) occupied[e]=0;
    for(const j of removed) {active[j]=1;for(const e of edges[j]) available[e]++;}
  }
}
search();
const signatureTypes={};
for(const [sig,e] of catalogue) {
  assert.equal(e.orbits.size*64,e.physical);
  const mult=[...e.marks.values()].sort((a,b)=>a-b);
  const tag=[shapes.get(sig).kind,e.physical,e.orbits.size,mult.join('.')].join('/');
  signatureTypes[tag]=(signatureTypes[tag]||0)+1;
}
assert.equal(catalogue.size,shapes.size);
if(process.argv.includes('--representatives')) {
  const families={};
  for(const [sig,e] of catalogue) {
    const sh=shapes.get(sig);
    if(key(sh.pairs.flat())!=='0,1,2,3,4,5'||sh.bit!==0) continue;
    families[sh.kind]={
      multiplicities:sig,
      matching:sh.pairs,
      normalizedSignedCharts:[...e.orbits].sort().map(s=>s.split('.').map(Number))
    };
  }
  assert.equal(families.parity.normalizedSignedCharts.length,40);
  assert.equal(families.cyclic.normalizedSignedCharts.length,20);
  console.log(JSON.stringify({endpointTriplesById:rows,families},null,2));
} else {
  console.log(JSON.stringify({nodes,signedSystems:leaves,distinctWeightVectors:catalogue.size,
    balancedCountByDoubled:balancedCount(shapes),countByType,signatureTypes,acrossRoots},null,2));
}
