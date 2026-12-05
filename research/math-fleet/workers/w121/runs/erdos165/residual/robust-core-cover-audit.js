"use strict";
function robustAudit(){
const pop=x=>{let n=0;for(;x;x&=x-1)n++;return n};
const bits=x=>{let a=[];for(;x;x&=x-1)a.push(31-Math.clz32(x&-x));return a};
function* subsets(x){for(let y=x;;y=(y-1)&x){yield y;if(!y)break}}
function assert(ok,msg){if(!ok)throw Error(msg)}
const counts={graphs:0,splitPunctures:0,signings:0,candidateChecks:0,nontrivialCandidates:0,strictWitnessBound:0,robustCertifies:0,ordinaryCertifies:0,strictCertificateImprovement:0,exactlyAllSigningsBad:0,strictCoreBound:0,targetedInstances:0};
let example=null;
function check(adj,S,X,Y,ind,targeted=false){
const n=adj.length,F=S&~X,O=((1<<n)-1)&~(S|Y),xs=bits(X),incid=[];
for(const x of xs)for(const u of bits(adj[x]&O))incid.push([x,u]);
if(incid.length>18)return;
const total=2**incid.length,us=[...subsets(O)].filter(U=>ind[U]),coreCount=new Map(us.map(U=>[U,0]));let actualBad=0,actualCoreSum=0,ordinarySum=0;
for(let t=0;t<total;t++){
 let sgn=Array(n).fill(0);for(const i of bits(t)){const [x,u]=incid[i];sgn[x]|=1<<u}
 const bad=new Set();
 for(const U of us){let A=0,B=0;for(const x of bits(F))if(adj[x]&U)A++;for(const x of xs){let T=adj[x]&U;if((T&sgn[x])&&(T&~sgn[x]))B++}if(A+B<pop(U))bad.add(U)}
 if(bad.size)actualBad++;
 ordinarySum+=bad.size;
 for(const U of bad){let minimal=true;for(const T of subsets(U))if(T!==U&&bad.has(T)){minimal=false;break}if(minimal){coreCount.set(U,coreCount.get(U)+1);actualCoreSum++}}
}
let robustSum=0,calcOrdinary=0;
for(const U of us){
 let A=0,eligible=true,coverage=0;
 for(const x of bits(F)){let T=adj[x]&U;if(T){A++;coverage|=T;if(pop(T)<2)eligible=false}}
 if(pop(U)>1&&coverage!==U)eligible=false;
 const d=pop(U)-A;
 let robust=0,ordinary=0;
 if(d>0){
  counts.nontrivialCandidates++;
  let poly=[1],oldPoly=[1],used=0;
  for(const x of xs){let r=pop(adj[x]&U),m=r===0?1:2,b=r>=4?2**r-2*(r+1):0,oldb=2**r-m;used+=r;
   let q=Array(poly.length+1).fill(0),oldq=q.slice();
   for(let i=0;i<poly.length;i++){q[i]+=poly[i]*m;q[i+1]+=poly[i]*b;oldq[i]+=oldPoly[i]*m;oldq[i+1]+=oldPoly[i]*oldb}poly=q;oldPoly=oldq
  }
  const extend=2**(incid.length-used);
  if(eligible)robust=(poly[d-1]||0)*extend;
  ordinary=oldPoly.slice(0,d).reduce((a,b)=>a+b,0)*extend;
 }
 const actual=coreCount.get(U);
 assert(actual<=robust,"robust candidate count");
 assert(robust<=ordinary,"robust bound dominated");
 if(robust<ordinary)counts.strictWitnessBound++;
 if(actual<robust)counts.strictCoreBound++;
 robustSum+=robust;calcOrdinary+=ordinary;counts.candidateChecks++;
}
assert(calcOrdinary===ordinarySum,"ordinary probability count exact");
assert(actualBad<=actualCoreSum&&actualCoreSum<=robustSum,"core covering");
if(robustSum<total){counts.robustCertifies++;assert(actualBad<total,"robust certificate")}
if(ordinarySum<total)counts.ordinaryCertifies++;
if(robustSum<total&&ordinarySum>=total){counts.strictCertificateImprovement++;if(!example){let es=[];for(let u=0;u<n;u++)for(let v=u+1;v<n;v++)if(adj[u]&(1<<v))es.push([u,v]);example={n,edges:es,S:bits(S),X:bits(X),Y:bits(Y),total,actualBad,actualCoreSum,robustSum,ordinarySum}}}
if(actualBad===total)counts.exactlyAllSigningsBad++;
counts.signings+=total;counts.splitPunctures++;if(targeted)counts.targetedInstances++;
}
for(let n=0;n<=5;n++){
 let es=[];for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)es.push([i,j]);
 for(let g=0;g<(1<<es.length);g++){
  let adj=Array(n).fill(0),tf=true;
  for(const i of bits(g)){const [u,v]=es[i];if(adj[u]&adj[v]){tf=false;break}adj[u]|=1<<v;adj[v]|=1<<u}
  if(!tf)continue;counts.graphs++;const all=(1<<n)-1,ind=Array(1<<n).fill(false);let rank=0;
  for(let U=0;U<=all;U++){ind[U]=bits(U).every(u=>!(adj[u]&U));if(ind[U])rank=Math.max(rank,pop(U))}
  for(let S=0;S<=all;S++){if(!ind[S]||pop(S)!==rank)continue;for(const X of subsets(S)){if(!X)continue;for(const Y of subsets(all&~S))check(adj,S,X,Y,ind)}}
 }
}
for(let a=4;a<=6;a++){
 const n=2*a,S=(1<<a)-1,O=S<<a,adj=Array.from({length:n},(_,i)=>i<a?O:S),ind=Array.from({length:1<<n},(_,m)=>(m&S)===0||(m&O)===0);
 for(let xcount=1;xcount<=Math.min(2,a);xcount++)check(adj,S,(1<<xcount)-1,0,ind,true)
}
return {...counts,example,passed:true}
}
console.log(JSON.stringify(robustAudit(), null, 2));
