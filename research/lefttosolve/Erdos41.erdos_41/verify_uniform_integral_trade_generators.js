"use strict";
// Native exact regression for UniformIntegralTradeGenerators.md.
// All integer vector/evaluation calculations below are exact small integers;
// rational capacity powers use BigInt. Prime quotient checks are not SNF.
const assert=(b,msg)=>{if(!b)throw Error(msg)};
const mod=(x,p)=>((x%p)+p)%p;
const zero=n=>Array(n).fill(0);
const add=(a,b)=>a.map((x,i)=>x+b[i]);
const sub=(a,b)=>a.map((x,i)=>x-b[i]);
const dot=(a,b)=>a.reduce((s,x,i)=>s+x*b[i],0);
const key=a=>a.join(",");
const word=(n,ids)=>{let v=zero(n);for(const i of ids)v[i]++;return v};
const records=(A,h,distinct=false)=>{
  let out=[],ids=[];function go(lo,d,s){if(!d){out.push({s,v:word(A.length,ids),ids:ids.slice()});return}
    for(let i=lo;i<A.length;i++){ids.push(i);go(i+(distinct?1:0),d-1,s+A[i]);ids.pop()}}
  go(0,h,0);return out
};
const isB3=A=>{let T=records(A,3);return new Set(T.map(t=>t.s)).size===T.length};
function greedy(n){let A=[0];for(let x=1;A.length<n;x++)if(isB3([...A,x]))A.push(x);return A}
function basis(n,p){
 const rows=Array(n).fill(null);let rank=0;
 const reduce=v=>{v=v.map(x=>mod(x,p));for(let i=0;i<n;i++)if(v[i]&&rows[i]){
  let x=v[i];for(let j=i;j<n;j++)v[j]=mod(v[j]-x*rows[i][j],p)}return v};
 const insert=v=>{v=reduce(v);let i=v.findIndex(x=>x!==0);if(i<0)return false;
  let a=1;while(mod(a*v[i],p)!==1)a++;
  rows[i]=v.map(x=>mod(x*a,p));rank++;return true};
 return {reduce,insert,get rank(){return rank}}
}
let c={donors:0,tripleWords:0,squarefreeFourWords:0,eightTrades:0,coverResidues:0,
  exactCarryChecks:0,telescopeChecks:0,residualChecks:0,modularQuotients:0,
  fourImageChecks:0,generatorChecks:0,actualAnchorChecks:0,quotientFibreChecks:0,
  translatedFibreChecks:0,syntheticCayleyCases:0,geodesicChecks:0,syntheticCoverChecks:0};
function cover(S,q){
 const Sset=new Set(S.map(x=>mod(x,q)));assert(Sset.size===S.length,"S mod q");
 let B=new Set;for(let x of S)for(let y of S)B.add(mod(x-y,q));
 const f=Array(q).fill(-1),F=[],occupied=new Set;
 for(let t=0;t<q;t++)if(f[t]===-1){
  F.push(t);for(let x of S){let y=mod(x+t,q);assert(!occupied.has(y),"disjoint cover");occupied.add(y)}
  for(let d of B){let y=mod(d+t,q);if(f[y]===-1)f[y]=t}}
 assert(f.every(x=>x>=0)&&F.length*S.length<=q,"maximal cover");
 return {F,f,B}
}
function donor(A){
 assert(isB3(A),"donor B3");const n=A.length,L=A[n-1]-A[0],q=3*L+1;
 const T=records(A,3),C=T.length;let num=BigInt(4*L+1+3*C),den=BigInt(C);
 const bound=num**15n,den15=den**15n;
 c.donors++;c.tripleWords+=C;
 const W=records(A,4,true),Wfull=records(A,4),first=new Map,rels=[];
 c.squarefreeFourWords+=W.length;
 for(let w of W){if(first.has(w.s)){let u=first.get(w.s);
   assert(u.ids.every(i=>!w.ids.includes(i)),"eight distinct");
   let v=sub(w.v,u.v);assert(dot(v,A)===0&&v.reduce((s,x)=>s+x,0)===0,"trade eval");rels.push(v);c.eightTrades++;
 }else first.set(w.s,w)}
 const {F,f,B}=cover(T.map(x=>x.s),q);let D=new Map;
 for(let i=0;i<C;i++)for(let j=0;j<C;j++){
  let d=mod(T[i].s-T[j].s,q);if(!D.has(d))D.set(d,[i,j])}
 const reps=f.map((ft,t)=>{let [i,j]=D.get(mod(t-ft,q));return sub(T[i].v,T[j].v)});
 assert(key(reps[0])===key(zero(n)),"zero representative");
 let P=new Set(F);for(let x of F)for(let y of F)P.add(mod(1+x-y,q));
 let increments=[],x=zero(n);
 for(let t=0;t<q;t++){
  assert(mod(dot(reps[t],A),q)===mod(t-f[t],q),"residue");
  assert(key(x)===key(reps[t]),"telescope");c.telescopeChecks++;c.coverResidues++;
  if(t+1<q){let v=sub(reps[t+1],reps[t]);increments.push(v);x=add(x,v)}
 }
 let carries=new Map;
 function check(v){let e=dot(v,A),r=mod(e,q);
  assert(P.has(r)&&Math.abs(e)<=6*L,"palette or range");assert(v.reduce((s,z)=>s+z,0)===0,"balanced");
  assert(v.reduce((s,z)=>s+Math.max(z,0),0)<=6,"six difference");
  if(!carries.has(r))carries.set(r,new Set);carries.get(r).add(e);assert(carries.get(r).size<=4,"four lifts");
  c.exactCarryChecks++;
 }
 for(let v of increments)check(v);
 // Every B element, not merely a single representative per physical gap.
 let residuals=[];
 for(let i=0;i<C;i++)for(let j=0;j<C;j++){
  let b=sub(T[i].v,T[j].v),t=mod(T[i].s-T[j].s,q),v=sub(b,reps[t]);
  assert(key(add(v,reps[t]))===key(b)&&mod(dot(v,A),q)===f[t],"residual");
  check(v);residuals.push(v);c.residualChecks++;
 }
 const U=increments.concat(residuals);
 for(let p of [2,3,5,101]){
  let R=basis(n,p);for(let v of rels)R.insert(v);c.modularQuotients++;
  let images=new Set(Wfull.map(w=>w.s+"|"+key(R.reduce(w.v))));
  // num is integer numerator of K; K*C=num.
  assert(BigInt(images.size)<=num,"four label growth");c.fourImageChecks+=Wfull.length;
  let H=basis(n,p);for(let v of rels)H.insert(v);
  let anchors=new Set([0]),fibres=new Map;
  for(let v of U){
   let e=dot(v,A),r=R.reduce(v),k=key(r);
   if(!fibres.has(e))fibres.set(e,new Map);
   let M=fibres.get(e);if(!M.has(k))M.set(k,v);
   if(H.insert(v))for(let i=0;i<n;i++)if(v[i])anchors.add(i);
  }
  assert(H.rank===n-1,"degree-zero generation");c.generatorChecks++;
  let J=basis(n,p);for(let v of rels)J.insert(v);for(let i of anchors)J.insert(word(n,[i]));
  assert(J.rank===n,"actual anchor generation");c.actualAnchorChecks++;
  let projT=T.map(t=>({s:t.s,v:R.reduce(t.v)})),total=0;
  for(let [e,M] of fibres){
   total+=M.size;assert(BigInt(M.size)*den15<=bound,"fibre bound");c.quotientFibreChecks++;
   // Check disjoint physical-evaluation translates in the modular image,
   // for a deterministic sample of up to 5 distinct elements per fibre.
   if(M.size>1){let out=new Set,k=0;for(let v of M.values()){
    let u=R.reduce(v);for(let t of projT){let z=(e+t.s)+"|"+key(add(u,t.v).map(x=>mod(x,p)));
      assert(!out.has(z),"disjoint fibre translates");out.add(z);c.translatedFibreChecks++}
    if(++k===5)break}
   }
  }
  assert(BigInt(total)*den15<=4n*BigInt(F.length*F.length+F.length)*bound,"total palette bound");
 }
}
const A=greedy(12);
for(let n of [7,8,9,10,11,12])donor(A.slice(0,n));
donor(A.filter((x,i)=>i%3!==2));donor(A.slice(0,9).map(x=>2*x+7));
function synthetic(){
 for(let q=1;q<=10;q++)for(let mask=1;mask<(1<<q);mask++){
  let S=Array.from({length:q},(_,i)=>i).filter(i=>mask>>i&1);
  let {F,B}=cover(S,q);c.syntheticCoverChecks+=q;
  let dist=Array(q).fill(-1),parent=Array(q).fill(-1),Q=[0];dist[0]=0;
  for(let i=0;i<Q.length;i++)for(let d of B){let x=mod(Q[i]+d,q);if(dist[x]<0){
    dist[x]=dist[Q[i]]+1;parent[x]=Q[i];Q.push(x)}}
  const M=Math.floor(q/S.length),h=2*M;
  for(let t of Q){
   assert(dist[t]<=2*M-1,"diameter");
   let path=[],v=t;while(v>=0){path.push(v);v=parent[v]}
   for(let i=0;i<path.length;i++)for(let j=i+2;j<path.length;j++)assert(!B.has(mod(path[i]-path[j],q)),"geodesic chord");
   assert((Math.floor(dist[t]/2)+1)*S.length<=q,"independent translates");c.geodesicChecks++;
  }
  let H=new Set([0]);for(let i=0;i<h;i++){let H2=new Set;for(let x of H)for(let d of B)H2.add(mod(x+d,q));H=H2}
  assert(H.size===Q.length&&Q.every(x=>H.has(x)),"bounded-order closure");c.syntheticCayleyCases++;
 }
}
synthetic();
assert(c.eightTrades>0&&c.translatedFibreChecks>0,"nonvacuous");
console.log(JSON.stringify(c));
