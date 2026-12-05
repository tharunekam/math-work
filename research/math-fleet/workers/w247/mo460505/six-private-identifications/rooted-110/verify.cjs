'use strict';

function singleFilling(dirs,fixed){
 const points=dirs.flatMap(d=>[2*d-1,2*d]),key=r=>r.slice().sort((a,b)=>a-b).join(','),required=new Set(fixed.map(key)),rows=[],pairs=[],by=Array.from({length:144},()=>[]),used=new Uint8Array(144),chosen=[];
 for(let i=0;i<12;i++)for(let j=i+1;j<12;j++)for(let k=j+1;k<12;k++)if((i>>1)!==(j>>1)&&(i>>1)!==(k>>1)&&(j>>1)!==(k>>1)){
  const r=[points[i],points[j],points[k]],p=[12*i+j,12*i+k,12*j+k],n=rows.length;rows.push(r);pairs.push(p);p.forEach(v=>by[v].push(n));
  if(required.has(key(r))){chosen.push(n);for(const e of p){if(used[e])throw Error('fixed row pair');used[e]=1;}}
 }
 function search(){if(chosen.length===20)return true;let best=null;for(let i=0;i<12;i++)for(let j=i+1;j<12;j++)if((i>>1)!==(j>>1)&&!used[12*i+j]){const opt=by[12*i+j].filter(n=>pairs[n].every(v=>!used[v]));if(!opt.length)return false;if(!best||opt.length<best.length)best=opt;}
 for(const n of best){const pp=pairs[n];for(const v of pp)used[v]=1;chosen.push(n);if(search())return true;chosen.pop();for(const v of pp)used[v]=0;}return false;}
 if(!search())throw Error('rooted filling unavailable');return chosen.map(n=>rows[n].slice().sort((a,b)=>a-b));
}

function denseAnchor(blocks,sections,template){
 const key=r=>r.slice().sort((a,b)=>a-b).join(','),signed=x=>x>0?2*x-1:-2*x;
 const planes=sections.map(S=>S.map(signed)),external=planes.flatMap(U=>template.map(row=>row.map(i=>U[i]))),root=Array.from({length:66},(_,i)=>[0,2*i+1,2*i+2]),known=new Map(root.map(r=>[key(r),r]));
 const directionPairs=new Set();
 for(const B of blocks){
  if(B.length!==6||new Set(B).size!==6||B.some(n=>!Number.isInteger(n)||n<1||n>66))throw Error('invalid direction row');
  for(let i=1;i<6;i++)for(let j=0;j<i;j++){const p=key([B[i],B[j]]);if(directionPairs.has(p))throw Error('repeated direction pair');directionPairs.add(p);}
  const U=new Set(B.flatMap(x=>[2*x-1,2*x]));for(const r of singleFilling(B,external.filter(r=>r.every(x=>U.has(x))))){const k=key(r);if(known.has(k))throw Error('duplicate transverse row');known.set(k,r);}
 }
 const A=[...known.values()].sort((a,b)=>a[0]-b[0]||a[1]-b[1]||a[2]-b[2]),t=new Int16Array(133*133).fill(-1),deg=new Uint8Array(133);
 for(const r of A)for(let i=0;i<3;i++){const a=r[i],b=r[(i+1)%3],c=r[(i+2)%3];if(t[133*a+b]>=0)throw Error('duplicate physical pair');t[133*a+b]=t[133*b+a]=c;deg[a]++;}
 for(const r of external){if(!known.has(key(r)))throw Error('missing external row');const d=r.map(x=>(x+1)>>1);if(blocks.filter(B=>d.every(x=>B.includes(x))).length!==1)throw Error('external line owner');}
 const U=blocks.map(B=>[0,...B.flatMap(d=>[2*d-1,2*d])]).concat(planes);let noncollinear=0;
 function close(seed){let r=seed.slice();for(let j=1;j<r.length&&r.length<14;j++)for(let i=0;i<j&&r.length<14;i++){let a=t[133*r[i]+r[j]];if(a>=0&&!r.includes(a))r.push(a);}return r;}
 for(const v of U){if(v.length!==13||new Set(v).size!==13||A.filter(r=>r.every(x=>v.includes(x))).length!==26)throw Error('incomplete plane');
  for(let j=2;j<13;j++)for(let i=1;i<j;i++)for(let k=0;k<i;k++){const seed=[v[k],v[i],v[j]];if(t[133*seed[0]+seed[1]]===seed[2])continue;
   if(key(close(seed))!==key(v))throw Error('prescribed triangle fails');noncollinear++;
  }
 }
 for(const c of [1,2,3]){const pencil=blocks.filter(B=>B.includes(c));if(pencil.length!==13||new Set(pencil.flat()).size!==66)throw Error('incomplete central pencil');}
 const stars=[...deg.keys()].filter(i=>deg[i]===66);
 if(![0,1,2,3,4,5,6].every(x=>stars.includes(x)))throw Error('missing full point star');
 const negative=close([1,3,16]);if(negative.length!==14)throw Error('check overflow seed');
 return {lines:A,summary:{rootBlocks:blocks.length,coveredDirectionPairs:directionPairs.size,wholePlanes:U.length,physicalLines:A.length,coveredPhysicalPairs:3*A.length,openPhysicalPairs:8778-3*A.length,externalLineIncidencesVerified:external.length,completePointStars:stars,noncollinearSeedsGeneratingTheirPlane:noncollinear,fixedFillingOverflow:{seed:[1,3,16],points:negative}}};
}

function projectedSections(blocks,forcedPair,after=0){
 const pair=new Int16Array(67*67).fill(-1),incident=Array.from({length:67},()=>[]);blocks.forEach((b,i)=>{for(const x of b)incident[x].push(i);for(let j=1;j<6;j++)for(let k=0;k<j;k++)pair[67*b[j]+b[k]]=pair[67*b[k]+b[j]]=i;});
 const chosen=forcedPair.slice(),active=new Uint8Array(67),use=new Uint8Array(blocks.length),found=new Map();let nodes=0;function flip(x,delta){active[x]+=delta;for(let id of incident[x])use[id]+=delta;}
 chosen.forEach(x=>flip(x,1));function feasible(x){return x>after&&!active[x]&&chosen.every(y=>pair[67*x+y]>=0)&&incident[x].every(i=>use[i]<3);}
 function search(){nodes++;let pivot=null;
  for(let j=1;j<chosen.length;j++)for(let i=0;i<j;i++){let id=pair[67*chosen[i]+chosen[j]];if(id<0||use[id]>3)return;if(use[id]===3)continue;if(chosen.length===13)return;let opts=blocks[id].filter(feasible);if(!opts.length)return;if(!pivot||opts.length<pivot.length)pivot=opts;}
  if(!pivot){if(chosen.length===13){const y=chosen.slice().sort((a,b)=>a-b);found.set(y.join(','),y);return;}pivot=Array.from({length:66},(_,i)=>i+1).filter(feasible);}
  for(const x of pivot){chosen.push(x);flip(x,1);search();flip(x,-1);chosen.pop();}
 }
 search();return {nodes,sections:[...found.values()]};
}

const fs = require('node:fs');
const path = require('node:path');
const read = name => fs.readFileSync(path.join(__dirname,name),'utf8');
const base = JSON.parse(read('../witness.json'));
const B = JSON.parse(read('root-blocks.json'));
const checked = denseAnchor(B,base.signedSections,base.template);
const archive = read('ambient-lines.txt').trim().split(/\n/).map(s=>s.trim().split(/\s+/).map(Number));
if(JSON.stringify(archive)!==JSON.stringify(checked.lines))throw Error('explicit table disagrees with reconstructed rows');
let nodes=0;const all=[];
for(let a=1;a<=54;a++)for(let b=a+1;b<=55;b++){
  const r=projectedSections(B,[a,b],b);nodes+=r.nodes;all.push(...r.sections);
}
const expected = base.signedSections.map(S=>S.map(Math.abs).sort((a,b)=>a-b).join(',')).sort();
if(JSON.stringify(all.map(S=>S.join(',')).sort())!==JSON.stringify(expected))throw Error('unexpected complete section support');
console.log(JSON.stringify({...checked.summary,allFullyOwnedProjectedSections:all.length,projectedTraceSearchStates:nodes},null,2));
