"use strict";
function makePairRing(C,S){
 const D=S[0]*S[1],f=[0n,1n];
 for(let i=2;i<6*D+6;i++)f.push((f[i-2]+f[i-1])%C);
 const A=[];for(let a=0;a<D;a++)A.push(f[6*a+2],f[6*a+4]);
 return {D,A,f};
}
function gcdPair(a,b){while(b)[a,b]=[b,a%b];return a<0n?-a:a;}
function sumDifferenceProduct(C,A,delta){
 let pr=1n;
 for(const a of A){
  const t=a+delta;let row=1n;
  for(let i=0;i<A.length;i++){
   row*=t-A[i];
   if((i&7)===7||i+1===A.length){pr=pr*(row%C)%C;row=1n;}
  }
 }
 return (pr+C)%C;
}
function canSeparate(C,A,delta){const keys=new Set(A);for(const a of A)if(keys.has((delta+a+C)%C))return false;return true;}
function screenPair(C,S,phase,left,right){
 const {D,A,f}=makePairRing(C,S);
 if(phase<0||phase>=6||left<0||left>=right||right>=D)throw Error("indices");
 const u=f[6*left+phase],v=f[6*right+phase],delta=((u*u-v*v)%C+C)%C;
 if(!canSeparate(C,A,delta))return {phase,left,right,identical_residue:true};
 const p=sumDifferenceProduct(C,A,delta),g=gcdPair(C,p);
 return {phase,left,right,identical_residue:false,ordered_pairs:A.length*A.length,
  residue:String(p),gcd:String(g)};
}
function evenOrdinaryTest(w,D,C) {
 const u=(5n*w*w+2n)%C;
 let a=2n,b=u;
 for(const bit of D.toString(2)){const c=(a*b-u)%C;if(bit==="0"){a=(a*a-2n)%C;b=c;}else{a=c;b=(b*b-2n)%C;}}
 return (a+1n+C)%C;
}
function separatingProduct(C,A,D,delta) {
 let p=1n;for(const a of A)p=p*evenOrdinaryTest(a+delta,D,C)%C;
 return p;
}
function auditOrdinaryTest(w,D,C){
 const u=(5n*w*w+2n)%C;let a=0n,b=1n;
 for(const bit of D.toString(2)){const t=a*a%C,v=(t*u+2n*a*b)%C,w=(b*b-t)%C;
  if(bit==="1"){a=(v*u+w)%C;b=-v;}else{a=v;b=w;}}
 return ((a*u+2n*b+1n)%C+C)%C;
}
function candidateCollisionGraph(C,S,phase){
 const {A,D,f}=makePairRing(C,S),Z=Array.from({length:D},(_,b)=>f[6*b+phase]**2n%C),mask=(1n<<51n)-1n;
 const table=new Map(),edges=new Set(),zero=[],mod=x=>x<0n?x+C:x;
 for(let i=0;i<D;i++)for(let j=i+1;j<D;j++){const id=i*D+j,delta=mod(Z[i]-Z[j]);if(!delta){zero.push(id);continue;}const k=Number(delta&mask),old=table.get(k);if(old===undefined)table.set(k,id);else if(typeof old==="number")table.set(k,[old,id]);else old.push(id);}
 function hit(id,v){const i=Math.floor(id/D),j=id%D;if(mod(Z[i]-Z[j])===v)edges.add(id);}
 for(const a of A)for(const b of A){if(a===b)continue;const v=mod(a-b),ids=table.get(Number(v&mask));if(ids===undefined)continue;if(typeof ids==="number")hit(ids,v);else for(const id of ids)hit(id,v);}
 for(const id of zero)edges.add(id);
 return {phase,size:D,edges:[...edges].sort((a,b)=>a-b).map(id=>[Math.floor(id/D),id%D])};
}
function colorCandidates(graph,vertices){
 const nn=graph.size,inside=new Set(vertices),adj=Array.from({length:nn},()=>new Set());
 for(const [a,b] of graph.edges)if(inside.has(a)&&inside.has(b)){adj[a].add(b);adj[b].add(a);}
 const colors=[],paint=new Int16Array(nn).fill(-1),pending=new Set(vertices);
 while(pending.size){
  let best=-1,largest=-1,deg=-1;
  for(const v of pending){const sat=new Set([...adj[v]].map(x=>paint[x]).filter(k=>k>=0)).size;
   if(sat>largest||sat===largest&&adj[v].size>deg){best=v;largest=sat;deg=adj[v].size;}}
  const forbidden=new Set([...adj[best]].map(x=>paint[x]));let k=0;while(forbidden.has(k))k++;
  (colors[k]??=[]).push(best);paint[best]=k;pending.delete(best);
 }
 for(const a of colors)a.sort((u,v)=>u-v);
 return colors;
}function designGaps(C,plan){
 const {f,A,D}=makePairRing(C,[23,31]),todo=new Set(),exact=new Set(),groups=[],gaps=[];
 function norm(x){return (x%C+C)%C;}
 const all=[0,1].map(p=>Array.from({length:D},(_,b)=>f[6*b+p]**2n%C));
 for(const {phase,parts} of plan){const Z=all[phase];
  for(const g of parts){for(let u=0;u<g.length;u++)for(let v=u+1;v<g.length;v++){
   const x=norm(Z[g[u]]-Z[g[v]]),low=x<C-x?x:C-x;if(x!==0n)todo.add(low);
  }}
 }
 return [...todo].sort((a,b)=>a<b?-1:a>b?1:0);
}
function gapPlan(graphs,chunk,partials) {
 const plans=[];
 for(const graph of graphs){const D=graph.size,g=[];
  if(partials){for(const q of [23,31])for(let c=0;c<D/q;c++){const v=Array.from({length:q},(_,i)=>c+i*(D/q));g.push(...colorCandidates(graph,v));}}
  else {for(const color of colorCandidates(graph,Array.from({length:D},(_,i)=>i)))for(let t=0;t<color.length;t+=chunk)g.push(color.slice(t,t+chunk));}
  plans.push({phase:graph.phase,parts:g});
 }
 return plans;
}function evaluateGapRange(C,gaps,begin,end,dual){
 const {A,D}=makePairRing(C,[23,31]),order=dual?A.slice().reverse():A,f=dual?auditOrdinaryTest:evenOrdinaryTest;
 if(begin<0||end>gaps.length||begin>=end)throw Error("gap bounds");
 const bad=[],groups=[];let product=1n;
 for(let off=begin;off<end;off+=128){let chunk=1n;
  for(let i=off;i<Math.min(end,off+128);i++){const delta=BigInt(gaps[i]);let u=1n;
   for(const a of order)u=u*f(a+delta,D,C)%C;
   const g=gcdPair(u,C);if(g!==1n)bad.push([i,String(delta),String(g)]);else chunk=chunk*u%C;
  }
  if(gcdPair(chunk,C)!==1n)throw Error("nonunit gap batch");
  groups.push(String(chunk));product=product*chunk%C;
 }
 return {begin,end,left:String(gaps[begin]),right:String(gaps[end-1]),bad,groups,product:String(product),gcd:"1"};
}
function scheduleGaps(C,graphs) {
 const result=[],seen=new Set(),levels=[];
 for(const [name,chunk,partial] of [["partial",0,true],["blocks45",45,false],["blocks90",90,false],["blocks180",180,false],["colors",357,false]]){
  const start=result.length,values=designGaps(C,gapPlan(graphs,chunk,partial));
  for(const x of values)if(!seen.has(x)){seen.add(x);result.push(x);}
  levels.push({name,new_begin:start,new_end:result.length,required_unique_gaps:values.length});
 }
 return {result,levels};
}
module.exports={candidateCollisionGraph,colorCandidates,designGaps,gapPlan,evaluateGapRange,scheduleGaps};
if(require.main===module){
 const fs=require("node:fs"),path=require("node:path"),read=n=>JSON.parse(fs.readFileSync(path.join(__dirname,n),"utf8"));
 const C=BigInt(read("composite-2139-source.json").residual),graphs=[0,1].map(p=>candidateCollisionGraph(C,[23,31],p));
 const {result,levels}=scheduleGaps(C,graphs),plan=read("composite-2139-square-graph.json");
 if(JSON.stringify(graphs)!==JSON.stringify(plan.graphs)||JSON.stringify(levels)!==JSON.stringify(plan.levels))throw Error("schedule or graph");
 for(const name of process.argv.slice(2)){const r=read(name);for(const dual of [false,true]){
   const z=evaluateGapRange(C,result,r.begin,r.end,dual);if(JSON.stringify(z)!==JSON.stringify(r))throw Error("gap certificate "+name);
  }console.log(name,r.end-r.begin,r.bad.length);}
}
