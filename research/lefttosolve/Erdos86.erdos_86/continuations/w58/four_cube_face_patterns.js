"use strict";

// Enumerate four-cube empty-face patterns through the cycle space of its
// dual graph. No graph solver, input tables, or external packages are used.
function verify(condition, message) {
  if (!condition) throw new Error(message);
}
function popcount(word) {
  let n = 0;
  for (word >>>= 0; word; word = (word & (word - 1)) >>> 0) n++;
  return n;
}
function permutations(items) {
  if (items.length === 0) return [[]];
  return items.flatMap(x => permutations(items.filter(y => y !== x)).map(p => [x,...p]));
}
const faces = [], edges = [], stars = Array(8).fill(0), corners = Array(16).fill(0);
for (let i=0; i<4; i++) for (let x=0; x<16; x++) if (!(x>>i&1)) edges.push([x,i]);
for (let u=0; u<8; u++) for (let v=u+1; v<8; v++) if ((u>>1)!==(v>>1)) {
  const id = faces.length;
  const moving = [0,1,2,3].filter(i=>i!==(u>>1) && i!==(v>>1));
  const boundary = edges.reduce((bits,[x,i],j)=>{
    const inFace=(x>>(u>>1)&1)===(u&1) && (x>>(v>>1)&1)===(v&1);
    return inFace && moving.includes(i) ? (bits | (1<<j)) >>> 0 : bits;
  },0);
  for(let x=0; x<16; x++) {
    if((x>>(u>>1)&1)===(u&1) && (x>>(v>>1)&1)===(v&1)) corners[x] |= 1<<id;
  }
  faces.push({u,v,boundary,moving:moving.reduce((bits,i)=>bits|(1<<i),0)});
  stars[u] |= 1<<id;
  stars[v] |= 1<<id;
  verify(popcount(boundary)===4,"face boundary");
}
const parents=Array.from({length:8},(_,i)=>i);
function root(i){return parents[i]===i ? i : root(parents[i]);}
const tree=[], chords=[];
for(let e=0;e<faces.length;e++){
  const {u,v}=faces[e], a=root(u), b=root(v);
  if(a===b) chords.push(e);
  else {parents[a]=b; tree.push(e);}
}
function treePath(start,end,prior) {
  if(start===end) return 0;
  for(const e of tree){
    const {u,v}=faces[e], next=u===start?v:v===start?u:-1;
    if(next<0 || next===prior) continue;
    const tail=treePath(next,end,start);
    if(tail!==null) return tail|(1<<e);
  }
  return null;
}
const basis=chords.map(e=>(1<<e)|treePath(faces[e].u,faces[e].v,-1));
verify(tree.length===7 && basis.length===17,"dual cycle space dimension");
for(const mask of basis) verify(stars.every(s=>popcount(mask&s)%2===0),"cycle parity");

// All boundary edges of an empty face have value zero. Other faces require
// odd edge parity; a successful linear system hence counts exact realizations.
function solveEdges(mask, forbidden) {
  const pivots=new Map();
  for(let i=0;i<faces.length;i++){
    let row=BigInt((faces[i].boundary & ~forbidden)>>>0), rhs=1-(mask>>i&1);
    while(row){
      const first=row & -row;
      const old=pivots.get(first);
      if(!old){pivots.set(first,[row,rhs]);break;}
      row ^= old[0]; rhs ^= old[1];
    }
    if(row===0n && rhs!==0) return 0;
  }
  return 2**(edges.length-popcount(forbidden)-pivots.size);
}
const counts={even:0,cornerBound:0,boundaryClosed:0,realizable:0,closedButUnrealizable:0,
  labelledGraphs:0,graphsWithEmptyFaces:0,byEmptyFaceCount:{}};
const exceptional=new Set();
for(let j=0,mask=0; j<2**basis.length; j++){
  if(j) mask ^= basis[31-Math.clz32(j & -j)];
  counts.even++;
  if(corners.some(s=>popcount(mask&s)>2)) continue;
  counts.cornerBound++;
  let common=15, forbidden=0;
  for(let e=0;e<faces.length;e++) if(mask>>e&1){
    common &= faces[e].moving;
    forbidden |= faces[e].boundary;
  }
  let closure=0;
  for(let e=0;e<faces.length;e++) if((faces[e].boundary & ~forbidden)===0) closure |= 1<<e;
  if(!common) exceptional.add(mask);
  if(closure!==mask) continue;
  counts.boundaryClosed++;
  verify(common!==0,"boundary-closed family without a common moving axis");
  const ways=solveEdges(mask, forbidden);
  if(!ways){counts.closedButUnrealizable++;continue;}
  counts.realizable++;
  counts.labelledGraphs+=ways;
  if(mask) counts.graphsWithEmptyFaces+=ways;
  const s=popcount(mask);
  counts.byEmptyFaceCount[s]=(counts.byEmptyFaceCount[s]||0)+ways;
}
// Independent replay of the prefix pruning used in the Lean source.
let prefixes=[0];const prefixCounts=[];
for(let length=1;length<=24;length++){
  const visited=(1<<length)-1, next=[];
  for(const old of prefixes) for(const word of [old,old|(1<<(length-1))]){
    if(corners.some(bits=>popcount(bits&word)>2)) continue;
    if(stars.some(bits=>(bits&~visited)===0 && popcount(bits&word)%2!==0)) continue;
    next.push(word);
  }
  prefixes=next;prefixCounts.push(next.length);
}
let excludedByClosure=0;
for(const word of prefixes){
  const common=faces.reduce((s,face,i)=>word>>i&1?s&face.moving:s,15);
  if(common!==0) continue;
  const forbidden=faces.reduce((s,face,i)=>word>>i&1?s|face.boundary:s,0);
  verify(faces.some((face,i)=>!(word>>i&1) && !(face.boundary & ~forbidden)),"terminal prefix");
  excludedByClosure++;
}
verify(prefixes.length===counts.cornerBound && excludedByClosure===exceptional.size,"DFS agrees with cycle space");
const actions=[];
for(const p of permutations([0,1,2,3])) for(let z=0;z<16;z++){
  const mapFacet=u=>2*p[u>>1]+((u&1)^(z>>p[u>>1]&1));
  actions.push(faces.map(({u,v})=>{
    const a=mapFacet(u), b=mapFacet(v);
    return faces.findIndex(f=>f.u===Math.min(a,b) && f.v===Math.max(a,b));
  }));
}
const noCommonFamilyCount=exceptional.size;
const orbits=[];
while(exceptional.size){
  const mask=exceptional.values().next().value, orbit=new Set();
  for(const action of actions){
    let image=0;
    for(let i=0;i<24;i++) if(mask>>i&1) image |= 1<<action[i];
    orbit.add(image);
  }
  for(const m of orbit) verify(exceptional.delete(m),"isometry left exception class");
  const forbidden=faces.reduce((s,f,i)=>(mask>>i&1)?s|f.boundary:s,0);
  const forciblyAdded=faces.filter((f,i)=>!(mask>>i&1) && !(f.boundary & ~forbidden)).length;
  orbits.push({representativeHex:mask.toString(16),size:orbit.size,emptyFaces:popcount(mask),forciblyAdded});
}
verify(counts.graphsWithEmptyFaces===2448,"labelled count agrees with independent Q4 census");
console.log(JSON.stringify({counts,noCommonFamilyCount,orbits,prefixCounts,excludedByClosure,kernelChecked:false},null,2));
