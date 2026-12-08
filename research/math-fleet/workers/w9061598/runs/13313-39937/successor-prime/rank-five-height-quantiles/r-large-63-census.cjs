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

function exactNamed(graph,rows,heights,rmin=(22169901989008385n)){const V=[...graph.roots.map(BigInt),...graph.candidates.map(x=>BigInt(x.q))],id=new Map(V.map((a,i)=>[String(a),i])),sup=graph.candidates.map(x=>x.support.map(z=>id.get(z))),T=2n**63n-1n,lo=2n**56n-1n,R=1n<<400n;let first=3;while(V[first]<lo)first++;const N=(R+1n)**5n*(rmin*rmin+1n),D=R**5n*rmin*rmin,hd=heights.map(v=>(1n<<BigInt(v))-1n),hN=hd.reduce((s,q)=>s*(q+1n),N),hD=hd.reduce((s,q)=>s*q,D);
const out=[];for(const {seed,index,xs} of rows){const h=32-xs.length,max=h-12,tips=new Set([0,1,2]);let n=4194304n,d=4196191n;for(let k=0;k<xs.length;k++){const j=id.get(xs[k]),p=V[j];n*=p+1n;d*=p;if(k){for(const t of sup[j-3])if(!tips.delete(t))throw Error('seed');tips.add(j)}}const possible=new Set(tips),future=[];for(let j=first;j<V.length;j++){if(!sup[j-3].every(t=>possible.has(t)))continue;possible.add(j);future.push(j)}const buckets=Array.from({length:max+1},(_,k)=>({a:(T+1n)**BigInt(h-k-hd.length)*hN,b:T**BigInt(h-k-hd.length)*hD}));let visited=0,witnesses=[],ok=0,counts={};function visit(start,tips,nums,denom,chosen){visited++;if(nums>=denom)return;const c=buckets[chosen.length];if(nums*c.a>=denom*c.b){ok++;counts[chosen.length]=(counts[chosen.length]||0)+1;if(witnesses.length<4)witnesses.push(chosen.map(j=>String(V[j])))}if(chosen.length===max)return;for(let k=start;k<future.length;k++){const j=future[k],sp=sup[j-3];if(!sp.every(t=>tips.has(t)))continue;const next=new Set(tips);for(const i of sp)next.delete(i);next.add(j);visit(k+1,next,nums*(V[j]+1n),denom*V[j],[...chosen,j])}}visit(0,tips,n,d,[]);out.push({seed,index,visited,ok,counts,witnesses})}return out}
const read=p=>JSON.parse(fs.readFileSync(path.join(__dirname,p),"utf8"));
const graph=b=>candidateGraph(read("../all-depth-regular-pool/large-tips/pool-"+b+".json").labels);
const g56=graph(56),g63=graph(63),base=seed.kept.map((xs,i)=>({seed:i,check:rank45Windows(g56,xs)}));
const small=read("closed-63-support-45.json").rows.flatMap(z=>z.indices.map(index=>({seed:z.seed,index,xs:base[z.seed].check.survivors[index]})));
const exact=exactNamed(g63,small,[66,69,69,69,69,69,69]);
const seen=read("r-large-63-census.json"),kept=exact.filter(z=>z.ok);assert.deepEqual(kept.map(z=>[z.seed,z.index,z.visited,z.ok,z.counts]),seen.summaryRows);
assert.deepEqual(kept.filter(z=>base[z.seed].check.survivors[z.index].length===16),seen.shortest);
assert.equal(exact.reduce((s,x)=>s+x.visited,0),387989);assert.equal(kept.reduce((s,x)=>s+x.ok,0),3422);console.log(exact.length,kept.length);
