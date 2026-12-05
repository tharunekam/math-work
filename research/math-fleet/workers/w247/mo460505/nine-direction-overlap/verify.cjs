#!/usr/bin/env node
const fs = require("node:fs");
const path = require("node:path");
function makePhysicalWitness(blocks,S,T,agreements){
 const vertices=lines=>[...new Set(lines.flat())].sort((a,b)=>a-b);
 const s=vertices(S),t=vertices(T);
 const index=L=>L.slice().sort((a,b)=>a-b).join(',');
 const equalTriple=(a,b)=>index(a)===index(b);
 const signed=(direction,side)=>1+2*direction+(side===0||agreements.includes(direction)?0:1);
 function localCompletion(required){
  const pair=(a,b)=>12*Math.max(a,b)+Math.min(a,b);
  const rows=[],cells=[],owners=Array.from({length:144},()=>[]);
  for(let c=2;c<12;c++)for(let b=1;b<c;b++)for(let a=0;a<b;a++){
   if((a>>1)===(b>>1)||(b>>1)===(c>>1))continue;
   const row=[a,b,c],keys=[pair(a,b),pair(a,c),pair(b,c)],r=rows.length;
   rows.push(row);cells.push(keys);for(const key of keys)owners[key].push(r);
  }
  const used=new Set(),selected=[];
  function choose(r){if(cells[r].some(p=>used.has(p)))return false;for(const p of cells[r])used.add(p);selected.push(r);return true;}
  function undo(r){selected.pop();for(const p of cells[r])used.delete(p);}
  for(const L of required){
   const r=rows.findIndex(row=>equalTriple(row,L));
   if(r<0)throw Error('invalid required line');
   if(!selected.includes(r)&&!choose(r))throw Error('inconsistent prescribed rows');
  }
  function solve(){
   if(selected.length===20)return true;
   let best=null;
   for(let key=0;key<144;key++){if(!owners[key].length||used.has(key))continue;
    const live=owners[key].filter(r=>cells[r].every(p=>!used.has(p)));
    if(!live.length)return false;if(!best||live.length<best.length)best=live;
   }
   for(const r of best){choose(r);if(solve())return true;undo(r);}return false;
  }
  if(!solve())throw Error('no local rooted completion');
  return Array.from({length:6},(_,j)=>[12,2*j,2*j+1]).concat(selected.map(r=>rows[r]));
 }
 const physical=[],allDirections=new Set(),directionOwner=new Map(),templates=new Map();
 for(const B of blocks){
  if(B.length!==6||new Set(B).size!==6||B.some(j=>j<0||j>=66))throw Error('invalid root block');
  for(let i=0;i<6;i++){allDirections.add(B[i]);for(let j=0;j<i;j++){const k=index([B[i],B[j]]);if(directionOwner.has(k))throw Error('repeated direction pair');directionOwner.set(k,physical.length);}}
  const required=[];
  for(const [side,V,lines] of [[0,s,S],[1,t,T]]){
   const sec=B.filter(v=>V.includes(v));if(sec.length!==0&&sec.length!==1&&sec.length!==3)throw Error('incorrect secant size');
   if(sec.length===3){if(!lines.some(L=>equalTriple(L,sec)))throw Error('non-Steiner secant');required.push(sec.map(v=>2*B.indexOf(v)+(signed(v,side)-1)%2));}
  }
  const cacheKey=required.map(index).sort().join('|');if(!templates.has(cacheKey))templates.set(cacheKey,localCompletion(required));
  const point=v=>v===12?0:signed(B[v>>1],0)+(v%2);
  physical.push(templates.get(cacheKey).map(L=>L.map(point)));
 }
 physical.push(S.map(L=>L.map(v=>signed(v,0))),T.map(L=>L.map(v=>signed(v,1))));
 const planeData=physical.map(lines=>({points:vertices(lines),lines:new Set(lines.map(index))})),pairOwners=new Map(),globalLines=new Set();
 for(const [i,lines] of physical.entries()){
  if(planeData[i].points.length!==13||lines.length!==26||planeData[i].lines.size!==26)throw Error('incorrect plane size');
  const local=new Set();
  for(const L of lines){const k=index(L);globalLines.add(k);for(let p=0;p<3;p++)for(let q=0;q<p;q++){const pair=index([L[p],L[q]]);if(local.has(pair))throw Error('duplicate intra-plane pair');local.add(pair);if(pairOwners.has(pair)&&pairOwners.get(pair)!==k)throw Error('incompatible physical lines');pairOwners.set(pair,k);}}
  if(local.size!==78)throw Error('incomplete physical STS');
 }
 for(let i=0;i<planeData.length;i++)for(let j=0;j<i;j++){
  const common=planeData[i].points.filter(v=>planeData[j].points.includes(v));
  if(common.length!==0&&common.length!==1&&(common.length!==3||!planeData[i].lines.has(index(common))||!planeData[j].lines.has(index(common))))throw Error('incorrect plane intersection');
 }
 const extA=planeData.at(-2),extB=planeData.at(-1);
 const eachExternalInRoot=physical.slice(-2).every(rows=>rows.every(L=>planeData.slice(0,-2).some(P=>P.lines.has(index(L)))));
 if(!eachExternalInRoot)throw Error('external line missing from its root plane');
 return {physical,stats:{rootBlocks:blocks.length,directionPairs:directionOwner.size,directions:allDirections.size,physicalPlanes:physical.length,physicalLines:globalLines.size,physicalPairs:pairOwners.size,projectedIntersection:s.filter(v=>t.includes(v)).length,physicalIntersection:extA.points.filter(v=>extB.points.includes(v)).length}};
}
const data = JSON.parse(fs.readFileSync(path.join(__dirname, "witness.json"), "utf8"));
const receipts = data.agreementVariants.map(a => makePhysicalWitness(data.rootBlocks, data.externalS, data.externalT, a));
for (const {stats} of receipts) { console.log(JSON.stringify(stats)); }
if (process.argv[2] === "--all-lines") {
  console.log(JSON.stringify(receipts.map(r => r.physical)));
}
