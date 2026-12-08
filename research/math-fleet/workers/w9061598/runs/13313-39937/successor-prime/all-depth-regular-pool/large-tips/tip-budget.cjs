"use strict";
const fs=require("node:fs"),path=require("node:path"),assert=require("node:assert/strict");
function closeTipBudget(labels){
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
 const freq=new Map();for(const row of candidates)for(const p of row.support)freq.set(p,(freq.get(p)||0)+1);
 const rootVals=[3n,5n,7n,19n,31n,223n,607n,3967n].map(p=>{let t=p+one,v=0;while(!(t&one)){t>>=one;v++}return v});
 const initialValuation=rootVals.reduce((s,x)=>s+x,0),initialTipProduct=roots.reduce((a,b)=>a*b,one),initial=989+initialValuation+initialTipProduct.toString(2).length,orientations=[];
 for(const mode of ['largest','smallest','frequent','infrequent']){
   const best=new Map(),choice=new Map(),origin=[];
   for(let i=candidates.length-1;i>=0;i--){const row=candidates[i],v=row.weight+(best.get(row.q)||0);
     if(!row.support.length){origin.push({q:row.q,capacity:v});continue}
     const p=mode==='largest'?row.support.at(-1):mode==='smallest'?row.support[0]:row.support.reduce((x,y)=>(mode==='frequent'?freq.get(x)>freq.get(y):freq.get(x)<freq.get(y))?x:y);
     if(v>(best.get(p)||0)){best.set(p,v);choice.set(p,row.q)}
   }
   const initialTips=roots.map(t=>({p:String(t),capacity:best.get(String(t))||0,next:choice.get(String(t))||null}));
   const futureNumerator=origin.reduce((s,x)=>s+x.capacity,0)+initialTips.reduce((s,x)=>s+x.capacity,0);
   orientations.push({mode,pure:origin.reverse(),initialTips,futureNumerator,maximum:initial+Math.ceil(futureNumerator/64)});
 }
 const upper=Math.min(...orientations.map(x=>x.maximum));return {labels:raw.length,eligible:candidates.length,rejections,initialValuation,initialTipProduct:String(initialTipProduct),initial,orientations,upper,required:3329,contradiction:upper<3329};
}
const read=s=>JSON.parse(fs.readFileSync(path.join(__dirname,s),"utf8"));
if(require.main===module)for(const b of [53,54,55,56]){const out=closeTipBudget(read("pool-"+b+".json").labels);assert.deepEqual(out,read("budget-"+b+".json"));console.log(b,out.labels,out.eligible,out.upper,out.required);}
module.exports={closeTipBudget};
