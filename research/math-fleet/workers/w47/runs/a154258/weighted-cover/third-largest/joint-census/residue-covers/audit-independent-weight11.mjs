#!/usr/bin/env node
import fs from "node:fs";
import path from "node:path";
import {fileURLToPath} from "node:url";
import {prepare, optimizer} from "./optimize-weighted-groups.mjs";
import {certifiedCapacity} from "./integer-complement-capacity.mjs";
function orderedGrid(p){const F=[0n,1n];for(let i=2;i<=320;i++)F.push(F[i-1]+F[i-2]);const seen=new Set,old=[],extra=[];
 function append(smax,tmax,dst){for(let s=2;s<=smax;s++)for(let t=2;t<=tmax;t++){const parity=Number(F[s]%2n+F[t]%2n);if(!parity||parity%2===p)continue;const v=F[s]+F[t]**2n;if(!seen.has(v)){seen.add(v);dst.push(v);}}}
 append(214,108,old);append(320,164,extra);let state=(714309+17*p)>>>0;
 for(let i=extra.length-1;i>0;i--){state=(Math.imul(1664525,state)+1013904223)>>>0;let j=state%(i+1);[extra[i],extra[j]]=[extra[j],extra[i]];}
 return {V:old.concat(extra),old:old.length};}

function restrict(A,fixed,limit=4){const I=[],J=Object.entries(fixed).map(([q,r])=>{let c=A.M.get(q);if(!c)throw Error('fixed missing '+q);return[c.L,c.tags.get(BigInt(r))];});for(let i=0;i<A.V.length;i++)if(J.every(([L,r])=>L[i]!==r))I.push(i);
let w=A.free,C=[];for(const [q,c]of A.M){if(Object.hasOwn(fixed,q))continue;let levels=new Uint16Array(c.width),remap=new Uint16Array(c.width),L=new Uint16Array(I.length),width=0,mx=0;
  for(let j=0;j<I.length;j++){let v=c.L[I[j]];if(!levels[v])remap[v]=width++;mx=Math.max(mx,++levels[v]);L[j]=remap[v];}
  if(mx<=limit)w+=mx;else C.push({L,width,max:mx,q:c.q});}C.sort((a,b)=>+a.q-+b.q);return{C,w,N:I.length};}

function repeated(V,ps,w){const uniq=prepare(V,[...new Set(ps)],w),M=new Map;for(let i=0;i<ps.length;i++){const q=ps[i],c=uniq.M.get(q);M.set(M.has(q)?q+"#"+i:q,c);}return{V,M,free:w};}
function auditModel(V,c,opt={}){
 const A=repeated(V,c.ps,c.w),primes=[3,5,7,11,13,17,19,23,29,31].filter(q=>A.M.has(String(q))),leaves=[];let nodes=0,min=Infinity;
 function go(fixed,d){nodes++;let P=restrict(A,fixed),B;const ts=[{rounds:0,tau:.01,eta:.45,groupLimit:12000},{rounds:18,tau:.01,eta:.45,groupLimit:12000},{rounds:45,tau:.004,eta:.20,groupLimit:30000}];
 for(let index=0;index<ts.length;index++){let t=ts[index];B=optimizer(P,{...t,noavg:true});if(B.capacity<B.total){let h=B.H,v=certifiedCapacity(P,h,t.groupLimit),mx=0,hash=2166136261;for(let z of h){mx=Math.max(mx,z);hash=Math.imul(hash^z,16777619)>>>0;}
 if(v.total!==B.total||v.capacity!==B.capacity)throw Error("independent check");let lower=Math.ceil((v.total-v.capacity)/mx);min=Math.min(min,lower);leaves.push({fixed,t:B.t,method:index,capacity:v.capacity,total:v.total,hash,minSurvivors:lower});return;}
 if(index===1&&B.ratio>1.13)break;}
 if(d>=primes.length||nodes>2000)throw Error("open "+[c.M,c.p,JSON.stringify(fixed),B.ratio]);const p=primes[d];
 for(let a=0;a<p;a++)go({...fixed,[p]:a},d+1);}
 if (opt.firstResidue === undefined) go({},0);
 else {
   if (primes[0]!==3 || ![0,1,2].includes(opt.firstResidue)) throw Error("invalid initial residue");
   go({3:opt.firstResidue},1);
 }
 return{p:c.p,M:c.M,samples:V.length,nodes,leaves,min};}
const directory = path.dirname(fileURLToPath(import.meta.url));
const read = name => JSON.parse(fs.readFileSync(path.join(directory, name), "utf8"));
const [domain,M,p,initial] = process.argv.slice(2);
if (!["compact","extended"].includes(domain)) throw Error("specify compact or extended, conductor, parity");
const model = read(domain === "compact" ? "weight11-compact-audit-models.json" : "weight11-hard-sector-input.json")[p+"-"+M];
if (!model) throw Error("unknown conductor and parity");
const g = orderedGrid(Number(p));
let grid;
if (domain === "compact") grid = g.V.slice(0,g.old);
else {
    const w = read("weight11-extended-covers.json").windows.find(w=>w.parity===Number(p)&&w.prefix>4608);
    const excluded = new Set(w.discarded);
    grid = g.V.slice(0,g.old+w.prefix).filter((_,i)=>!excluded.has(i));
    if (grid.length!==w.samples) throw Error("certified sample mismatch");
}
const first = initial===undefined ? undefined : Number(initial);
console.log(JSON.stringify({first_residue:first??null,...auditModel(grid,model,{firstResidue:first})}));
