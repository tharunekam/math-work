// Reproduce the finite closure of the two coordinate-certified square catalogs,
// then search for a complete prefix partition containing a newly constructed square.
import {readFileSync} from "node:fs";
import {gunzipSync} from "node:zlib";
import {createHash} from "node:crypto";
import {allLifts} from "./signed_squared_square_lifts.mjs";
const read=name=>readFileSync(new URL(name,import.meta.url),"utf8");
const finite=JSON.parse(read("../r121/finite-square-inventory-masks.json"));
const compressed=Buffer.from(finite.gzip_base64,"base64");
if(createHash("sha256").update(compressed).digest("hex")!==finite.compressed_sha256)throw Error("Catalog hash mismatch");
const base=new Set();
let previous=0n,delta=0n,shift=0n;
for(const b of gunzipSync(compressed)){
  delta|=BigInt(b&127)<<shift;
  if(b&128){shift+=7n;continue;}
  previous+=delta;base.add(previous.toString(16));delta=0n;shift=0n;
}
if(shift!==0n||base.size!==finite.mask_count)throw Error("Incomplete catalog");
const perfect=read("./perfect-square-seeds-21-24.jsonl").trim().split(/\r?\n/).map(JSON.parse);
const imperfect=JSON.parse(read("./imperfect-squared-layouts-13-20.json")).seeds.map(({side,squares})=>[side,squares.map(([s,x,y])=>[s,x,y,s,s])]);
const cap=126;
for(const [side,tiles] of [...perfect,...imperfect]){
  const result=allLifts(side,tiles,cap,0);
  for(const k of result.out?.keys()??[])base.add(k);
}
const donors=JSON.parse(read("./squared-square-rectangular-donors-126.json")).donors;
function obtain(base,donors,cap) {
 const bit=k=>1n<<BigInt(k-1);const old=new Set(base), candidates=new Map(), counts={pairsTried:0,disjoint:0,known:0};
 const byParent=new Map();
 for(const [id] of Object.entries(donors)){
   const [p,hex]=id.split(":");const label=+p;
   if(label>cap)continue;
   if(!byParent.has(label))byParent.set(label,[]);
   byParent.get(label).push([BigInt("0x"+hex),id]);
 }
 for(const src of base){
   const mask=BigInt("0x"+src);
   for(const [k,ds] of byParent){
     if(!(mask&bit(k)))continue;
     const rest=mask^bit(k);
     for(const [m,key] of ds){
       counts.pairsTried++;
       if(rest&m)continue;
       counts.disjoint++;
       const hex=(rest|m).toString(16);
       if(old.has(hex)){counts.known++;continue;}
       if(!candidates.has(hex))candidates.set(hex,[src,key]);
     }
   }
 }
 return {counts,candidates:[...candidates]};
}
function coverPrefix(oldMasks,recipes,cap) {
 const original=oldMasks.map(h=>BigInt("0x"+h)),added=Object.keys(recipes).map(h=>BigInt("0x"+h)),domain=[...original,...added];
 const hits=[];
 let searches=0,nodes=0,compatible=0;
 for(const anchor of added){
   const options=domain.filter(m=>!(m&anchor));
   compatible+=options.length;
   const byMax=Array.from({length:cap+1},()=>[]);
   for(const mask of options)byMax[mask.toString(2).length].push(mask);
   const cache=new Set();
   function find(need,path){
     nodes++;
     if(!need)return path.slice();
     if(cache.has(need))return null;
     const high=need.toString(2).length;
     for(const candidate of byMax[high]){
       if((candidate&need)!==candidate)continue;
       path.push(candidate);const out=find(need^candidate,path);path.pop();
       if(out)return out;
     }
     cache.add(need);
     return null;
   }
   for(let n=anchor.toString(2).length;n<=cap;n++){
     searches++;
     const need=((1n<<BigInt(n))-1n)^anchor;if(!need)continue;
     const out=find(need,[]);
     if(out)hits.push({n,boards:[anchor,...out].map(b=>b.toString(16))});
   }
 }
 return {searches,nodes,compatible,hits};
}
const original=[...base],seen=new Set(base),recipes={},levels=[];
let pending=original;
while(pending.length){
  const round=obtain(pending,donors,cap);
  const next=[];
  for(const [hex,recipe] of round.candidates){
    if(seen.has(hex))continue;
    seen.add(hex);next.push(hex);recipes[hex]=recipe;
  }
  levels.push({incoming:pending.length,...round.counts,newBoards:next.length});
  pending=next;
}
const result=coverPrefix(original,recipes,cap);
const control=coverPrefix(["3"],{c:[]},4);
if(control.hits.length!==1||control.hits[0].n!==4)throw Error("Exact-cover control failed");
console.log(JSON.stringify({baseline:base.size,levels,result,recipes}));
