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
 const unknown=2n**43n,cor=[2n**64n,13313n**6n,39937n**6n,unknown**2n,unknown**2n,unknown**2n];
 const cn=cor.reduce((a,b)=>a*(b+1n),1n),cd=cor.reduce((a,b)=>a*b,1n);
 const hi=Array.from({length:33},(_,h)=>{const exponents=[...Array(Math.max(0,h-12)).fill(56),56,57,58,58,59,59,60,60,61,61,61,61];return exponents.reduce(([a,b],k)=>[a*(1n<<BigInt(k)),b*((1n<<BigInt(k))-1n)],[cn,cd])});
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
const read=s=>JSON.parse(fs.readFileSync(path.join(__dirname,s),"utf8"));
const graph=candidateGraph(read("../all-depth-regular-pool/large-tips/pool-56.json").labels);
if(require.main===module)for(const f of fs.readdirSync(__dirname).filter(x=>/^seed-group-/.test(x))){const rows=read(f);for(const r of rows)assert.deepEqual(rank45Windows(graph,seed.kept[r.seed]),r.check);console.log(f);}
module.exports={rank45Windows};
