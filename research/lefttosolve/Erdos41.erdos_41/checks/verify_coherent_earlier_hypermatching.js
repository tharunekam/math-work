function checkHyper(){
"use strict";
const a=(x,m="failed")=>{if(!x)throw Error(m)};
const prod=x=>x.reduce((s,v)=>s*BigInt(v),1n);
let seed=942811;function rnd(n){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>9)%n}
const counts={systems:0,hyperedges:0,independent_sets:0,nonvacuous_bounds:0,jensen:0,large_groupings:0,actual_centres:0,actual_threeplus_centres:0,old_anchor_checks:0,group_incidence_checks:0};
function tuples(n,t,fn,start=0,S=[]){if(S.length===t){fn(S);return;}for(let i=start;i<=n-(t-S.length);i++){S.push(i);tuples(n,t,fn,i+1,S);S.pop();}}
function fall(x,t){let v=1n;for(let i=0;i<t;i++)v*=BigInt(Math.max(x-i,0));return v;}
function run(P,T,t,exhaust){
 const s=P.length,k=T.length,span=Math.max(...P)-Math.min(...P),M=T.map(x=>x.length),W=T.map(x=>Math.max(...x)-Math.min(...x)+span+1),MM=prod(M),WW=prod(W);
 const S=T.map(x=>new Set(x));
 const good=G=>{const L=T.map((x,j)=>x.filter(b=>G.every(i=>S[j].has(b+P[G[0]]-P[i]))).length);
 return 2n*WW**BigInt(t-1)*prod(L)>=MM**BigInt(t);};
 if(exhaust){
  const edges=[];
  tuples(s,t,G=>{if(good(G)){edges.push(G.reduce((v,i)=>v|(1<<i),0));counts.hyperedges++;}});
  for(let mask=1;mask<(1<<s);mask++){
   let r=0;for(let i=0;i<s;i++)r+=(mask>>i)&1;
   if(edges.every(e=>(e&mask)!==e)){a(BigInt(r)*MM<2n*BigInt(t*t)*WW);counts.independent_sets++;}
   if(BigInt(r)*MM>=2n*BigInt(t*t)*WW){a(edges.some(e=>(e&mask)===e));counts.nonvacuous_bounds++;}
  }
 }else{
  // A dense interval example permits direct constructive groups.
  let left=Array.from({length:s},(_,i)=>i);
  while(left.length>=t){const G=left.slice(0,t);a(good(G));left=left.slice(t);counts.large_groupings++;}
  a(BigInt(left.length)*MM<2n*BigInt(t*t)*WW);
 }
 counts.systems++;
}
for(let j=0;j<180;j++){
 const s=3+rnd(7),t=2+rnd(Math.min(s,4)-1),k=1+rnd(3);
 const P=Array.from({length:s},(_,i)=>i);
 const T=Array.from({length:k},()=>{let z=Array.from({length:5+rnd(15)},(_,i)=>i).filter(()=>rnd(10)<7);return z.length?z:[0]});
 run(P,T,t,true);
}
for(let t=2;t<=7;t++)run(Array.from({length:200},(_,i)=>i),Array.from({length:3},()=>Array.from({length:1400},(_,i)=>i)),t,false);
// Exact Jensen checks for arbitrary finite covering multiplicities.
for(let trial=0;trial<1200;trial++){
 const W=1+rnd(40),t=2+rnd(7),C=Array.from({length:W},()=>rnd(30)),total=C.reduce((s,c)=>s+c,0);
 const lhs=C.reduce((s,c)=>s+fall(c,t),0n)*BigInt(W)**BigInt(t-1);
 const rhs=BigInt(Math.max(0,total-(t-1)*W))**BigInt(t);
 a(lhs>=rhs);counts.jensen++;
}
for(const p of [43,59,71,97]){
 const B=4*p,A=Array.from({length:p},(_,i)=>i+B*((i*i)%p)+B*B*((i*i*i)%p));
 for(let trial=0;trial<8;trial++){
  const ids=Array.from({length:p},(_,i)=>i);for(let i=p-1;i>0;i--){const j=rnd(i+1);[ids[i],ids[j]]=[ids[j],ids[i]];}
  const P=ids.slice(0,6),E=ids.slice(6),R=[[],[],[]];E.forEach((i,j)=>R[j%3].push(i));
  const T=new Map();for(const x of R[0])for(const y of R[1])for(const z of R[2]){const v=A[x]+A[y]+A[z];a(!T.has(v));T.set(v,[x,y,z]);}
  const centers=new Map();
  for(const d of P)for(const [v,U] of T){const z=A[d]+v;let L=centers.get(z);if(!L)centers.set(z,L=[]);L.push([d,U]);}
  const incidence=new Map();
  for(const L of centers.values()){
   counts.actual_centres++;
   const old=new Set();for(const [d,U] of L){for(const u of U){a(!old.has(u));old.add(u);counts.old_anchor_checks++;}}
   if(L.length>=3){counts.actual_threeplus_centres++;const G=L.map(x=>x[0]).sort((x,y)=>x-y).join(",");let I=incidence.get(G);if(!I)incidence.set(G,I=new Map());for(const u of old)I.set(u,(I.get(u)||0)+1);}
  }
  for(const [G,I] of incidence){const t=G.split(",").length;for(const v of I.values()){a(v<=t*E.length**2);counts.group_incidence_checks++;}}
 }
}
return counts;
}
console.log(JSON.stringify(checkHyper()));
