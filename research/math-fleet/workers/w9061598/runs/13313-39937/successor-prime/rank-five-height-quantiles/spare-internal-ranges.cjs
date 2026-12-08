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

function ratioChains(bits, r0=22169901989008385n){
 const cutoff=(1n<<BigInt(bits))-1n;
 if((cutoff+1n)/r0>=446n)throw Error("the power-of-two multiplier proof needs a new analysis");
 const prime=[];for(let t=2;t<=251;t++)if(prime.every(p=>t%p))prime.push(t);
 function extend(A,B,word,prefix,all){const val=BigInt(A)*r0-BigInt(B);if(val>=cutoff)return;
  const line=[...prefix,{A,B,word}];all.push(line);
  for(let j=2;BigInt(j)*val-1n<cutoff;j*=4)extend(j*A,j*B+1,word.concat(Math.log2(j)),line,all);
 }
 const options=[];for(let a=2;;a+=2){const A=2**a;if(BigInt(A)*r0-1n>=cutoff)break;const paths=[[]];extend(A,1,[a],[],paths);options.push(paths)}
 let combinations=0,consistent=0,rawMax=0,max=0,attaining=null;const obstructions={},ratios={};
 function walk(i,F,chosen){if(i<options.length){for(const line of options[i])walk(i+1,[...F,...line],[...chosen,line.map(x=>x.word)]);return}
  combinations++;rawMax=Math.max(rawMax,F.length);
  const residues={};
  for(const l of prime){let a=[];
   for(let v=1;v<l;v++){if(39936%l===0&&v!==13313%l)continue;if(F.every(x=>(x.A*v-x.B)%l!==0))a.push(v)}
   if(a.length===0){obstructions[l]=(obstructions[l]||0)+1;return}
   if(l<=19)residues[l]=a;
  }
  const [num,den]=F.reduce(([u,v],x)=>{const q=BigInt(x.A)*r0-BigInt(x.B);return [u*(q+1n),v*q]},[1n,1n]);const internal=F.length-chosen.filter(t=>t.length).length,key=F.length+"/"+internal,prev=ratios[key];if(!prev||num*BigInt(prev.den)>den*BigInt(prev.num))ratios[key]={num:String(num),den:String(den),chain:chosen};consistent++;if(F.length>max){max=F.length;attaining={chains:chosen,residues}}
 }
 walk(0,[],[]);return {bits,cutoff:String(cutoff),lowerRInclusive:String(r0),roots:options.length,options:options.map(v=>v.length),combinations,consistent,rawMax,max,ratios,obstructions,attaining,consequenceAtLeast:12-max};
}

function exactNamedWeighted(graph,rows,heights,words,rmin=22169901989008385n){const V=[...graph.roots.map(BigInt),...graph.candidates.map(x=>BigInt(x.q))],id=new Map(V.map((a,i)=>[String(a),i])),sup=graph.candidates.map(x=>x.support.map(z=>id.get(z))),T=2n**63n-1n,lo=2n**56n-1n,R=1n<<400n;let first=3;while(V[first]<lo)first++;const N=(R+1n)**5n*(rmin*rmin+1n),D=R**5n*rmin*rmin,hd=heights.map(v=>(1n<<BigInt(v))-1n),hN=hd.reduce((s,q)=>s*(q+1n),N),hD=hd.reduce((s,q)=>s*q,D);
const out=[];for(const {seed,index,xs} of rows){const h=32-xs.length,max=h-12,tips=new Set([0,1,2]);let n=4194304n,d=4196191n;for(let k=0;k<xs.length;k++){const j=id.get(xs[k]),p=V[j];n*=p+1n;d*=p;if(k){for(const t of sup[j-3])if(!tips.delete(t))throw Error('seed');tips.add(j)}}const possible=new Set(tips),future=[];for(let j=first;j<V.length;j++){if(!sup[j-3].every(t=>possible.has(t)))continue;possible.add(j);future.push(j)}const buckets=Array.from({length:max+1},(_,k)=>Object.entries(words.ratios).filter(([s])=>{const [m,i]=s.split("/").map(Number);return m<=h-k-hd.length && k+i<=h-12}).map(([s,r])=>{const m=Number(s.split("/")[0]),f=h-k-m-hd.length;return {m,a:(T+1n)**BigInt(f)*hN*BigInt(r.num),b:T**BigInt(f)*hD*BigInt(r.den),minN:(T+1n)**BigInt(m),minD:T**BigInt(m)}}));let visited=0,witnesses=[],ok=0,counts={};function visit(start,tips,nums,denom,chosen){visited++;if(nums>=denom)return;const c=buckets[chosen.length];if(c.some(v=>nums*v.a>=denom*v.b && nums*v.minN<denom*v.minD)){ok++;counts[chosen.length]=(counts[chosen.length]||0)+1;if(witnesses.length<4)witnesses.push(chosen.map(j=>String(V[j])))}if(chosen.length===max)return;for(let k=start;k<future.length;k++){const j=future[k],sp=sup[j-3];if(!sp.every(t=>tips.has(t)))continue;const next=new Set(tips);for(const i of sp)next.delete(i);next.add(j);visit(k+1,next,nums*(V[j]+1n),denom*V[j],[...chosen,j])}}visit(0,tips,n,d,[]);out.push({seed,index,visited,ok,counts,witnesses})}return out}
const read=p=>JSON.parse(fs.readFileSync(path.join(__dirname,p),"utf8"));
const graph=b=>candidateGraph(read("../all-depth-regular-pool/large-tips/pool-"+b+".json").labels);
const graph56=graph(56),g=graph(63),seeds=JSON.parse(JSON.stringify(seed.kept));
const base=seeds.map((x,i)=>({seed:i,check:rank45Windows(graph56,x)}));assert(base.every(x=>!x.check.aborted));
const input=read("closed-63-support-45.json").rows.flatMap(z=>z.indices.map(index=>({seed:z.seed,index,xs:base[z.seed].check.survivors[index]})));
for(const b of [54,55,56,57,58,59,60,61]){const r=b===54?22169901989008385n:2n**BigInt(b),ws=ratioChains(63,r),v=exactNamedWeighted(g,input,[66,69,75,75,75,75,75,163],ws,r);const picks=[],lengths={};for(let i=0;i<v.length;i++){const z=v[i];if(!z.ok)continue;picks.push([z.seed,z.index,z.ok]);const n=input[i].xs.length;lengths[n]=(lengths[n]||0)+1}const rec={lower:String(r),possibleProfiles:picks.length,possibleSelections:picks.reduce((s,z)=>s+z[2],0),lengths,visited:v.reduce((s,z)=>s+z.visited,0),validChains:ws.consistent,picks};assert.deepEqual(rec,read("spare-and-internal/r-"+b+".json"));console.log("E1052_RESIDUAL_FLOOR",b,rec.possibleProfiles,rec.possibleSelections,rec.visited,rec.validChains)}
