"use strict";
const fs=require("node:fs"),path=require("node:path"),assert=require("node:assert/strict");
const {seed}=require("../replay-rank-five-2p50.cjs");
function candidateGraph(labels){
 const marks=[13313n,39937n,1238926361552897n],raw=labels.map(BigInt),roots=[223n,607n,3967n],allFactors=[...new Set([...roots,...raw])].sort((a,b)=>a<b?-1:1);
 const one=1n;let D=one;function gcd(a,b){while(b)[a,b]=[b,a%b];return a}
 for(const t of allFactors){if(gcd(D,t)!==one||marks.some(m=>gcd(t,m)!==one))throw Error("non-coprime simple factor");D*=t}
 const permanent=new Set(roots.map(String)),candidates=[],rejections={square:0,unreachable:0};
 for(const q of raw){if(q<=3967n)continue;let h=q+1n,a=0,M=one;
   while(!(h&one)){h>>=one;a++}for(const m of marks)while(h%m===0n){h/=m;M*=m}
   const support=[];let square=false;
   for(const t of allFactors){if(t>h)break;if(h%t!==0n)continue;support.push(t);h/=t;while(h%t===0n){h/=t;square=true}}
   if(h!==one)throw Error("unrecognized successor factor of "+q);if(square){rejections.square++;continue}
   if(support.reduce((x,y)=>x*y,one)*(one<<BigInt(a))*M!==q+one)throw Error("incorrect decomposition");
   if(support.some(t=>!permanent.has(String(t)))){rejections.unreachable++;continue}
   if(support.some(t=>t>=q))throw Error("cycle");
   permanent.add(String(q));
   const weight=128*a+(M===one?0:(M**64n).toString(2).length);
   candidates.push({q:String(q),a,M:String(M),support:support.map(String),weight});
 }
 return {roots,candidates};
}

function rank45Windows(graph,seed,limit=2500000){
 const values=[...graph.roots,...graph.candidates.map(x=>BigInt(x.q))],ix=new Map(values.map((p,i)=>[String(p),i])),sup=graph.candidates.map(r=>r.support.map(p=>ix.get(p))),tips=new Set([0,1,2]);
 for(const p of seed.slice(1)){const j=ix.get(String(p));for(const t of sup[j-3])if(!tips.delete(t))throw Error('invalid seed');tips.add(j)}
 const initialNumer=seed.reduce((s,p)=>s*(BigInt(p)+1n),4194304n),initialDenom=seed.reduce((s,p)=>s*BigInt(p),4196191n);
 const rmin=22169901989008385n,H=2n**400n,cor=[H,H,H,H,H,rmin*rmin];
 const cn=cor.reduce((a,b)=>a*(b+1n),1n),cd=cor.reduce((a,b)=>a*b,1n);
 const hi=Array.from({length:33},(_,h)=>{const exponents=[...Array(Math.max(0,h-12)).fill(56),56,57,58,58,59,66,69,69,69,69,69,69];return exponents.reduce(([a,b],k)=>[a*(1n<<BigInt(k)),b*((1n<<BigInt(k))-1n)],[cn,cd])});
 function first(x){let a=3,b=values.length;while(a<b){const m=(a+b)>>1;if(values[m]<x)a=m+1;else b=m}return a}
 let nodes=0,over=0,empty=0,aborted=false;const survivors=[],counts={};
 function dfs(last,tset,rn,rd,row){if(aborted)return;if(++nodes>limit){aborted=true;return}
   const len=row.length,k=20-len,h=32-len;if(k<0||h<12)throw Error("support accounting");const [num,den]=hi[h];if(rn*num>=rd*den){
     survivors.push(row.map(String));counts[len]=(counts[len]||0)+1;
   }
   if(!k)return;
   const dy=rd*hi[12][1],gap=dy-rn*hi[12][0],qMax=gap>0n?BigInt(k)*dy/gap:(1n<<56n)-1n;
   const nextFloor=rn/(rd-rn)+1n,lo=first(nextFloor>last?nextFloor:last);let used=0;
   for(let j=lo;j<values.length&&values[j]<=qMax;j++){const ss=sup[j-3];if(!ss.every(t=>tset.has(t)))continue;
     const q=values[j],n=rn*(q+1n),d=rd*q;if(n>=d){over++;continue}const next=new Set(tset);for(const t of ss)next.delete(t);next.add(j);
     used++;dfs(q+1n,next,n,d,[...row,q]);if(aborted)return;
   }if(!used)empty++;
 }
 dfs(2n**24n-1n,tips,initialNumer,initialDenom,seed.map(BigInt));return {nodes,over,empty,aborted,counts,survivors};
}

function spareHeights(lowList){const core=[3n,5n,7n,19n,31n,223n,607n],valuation=x=>{let a=0;while(!(x&1n)){a++;x>>=1n}return a};const records=[];for(const {seed,index,xs} of lowList){const all=[...core,...xs.map(BigInt)],v=all.reduce((u,q)=>u+valuation(q+1n),0),bits=all.reduce((u,q)=>u*q,1n).toString(2).length,L=xs.length,heights=[];for(let k=0;k<=20-L;k++){const t=21-L-k;const e=Math.floor((3328-989-v-bits-126*k)/(2*t)),width=bits+63*k+e*t;if(e<63||width>=4000)throw Error('bad bound');heights.push({k,t,e,width})}records.push({seed,index,L,v,bits,e:Math.min(...heights.map(z=>z.e)),choices:heights})}return records}
const read=p=>JSON.parse(fs.readFileSync(path.join(__dirname,p),"utf8"));
const g=candidateGraph(read("../all-depth-regular-pool/large-tips/pool-56.json").labels),xs=JSON.parse(JSON.stringify(seed.kept));
const base=xs.map(s=>rank45Windows(g,s));assert(base.every(x=>!x.aborted));
const named=read("closed-63-support-45.json").rows.flatMap(z=>z.indices.map(index=>({seed:z.seed,index,xs:base[z.seed].survivors[index]})));
const r=spareHeights(named),groups={};for(const z of r){const a=groups[z.L]??={rows:0,least:Infinity,greatest:0};a.rows++;a.least=Math.min(a.least,z.e);a.greatest=Math.max(a.greatest,z.e)}const actual={rangeByLowCount:groups,rows:r.map(z=>[z.seed,z.index,z.L,z.v,z.bits,z.e]),maximumLayerWidth:Math.max(...r.flatMap(z=>z.choices.map(t=>t.width)))};assert.deepEqual(actual,read("spare-height-45.json"));console.log(JSON.stringify(groups));
