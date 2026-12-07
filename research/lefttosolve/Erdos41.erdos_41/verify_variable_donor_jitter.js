"use strict";
const L=24,origin=[1,2,5,27,39,84,127];
const triples=new Set();
for(let i=0;i<origin.length;i++)for(let j=i;j<origin.length;j++)for(let k=j;k<origin.length;k++){
  const v=origin[i]+origin[j]+origin[k];if(triples.has(v))throw Error("non-B3 donor");triples.add(v);}
let seed=4107;
const rng=()=> (seed=(Math.imul(seed,1664525)+1013904223)>>>0);
const totals={profiles:0,sharedInside:0,oneShared:0,twoShared:0,threeShared:0,samePhysical:0,good:0};
function run(widths) {
  const options=origin.map((a,i)=>Array.from({length:widths[i]},(_,d)=>{
    const v=(rng()>>>16)%(1+L/widths[i]); return {a:i,x:a+d,v};
  }).filter(e=>e.v>0));
  const flat=options.flat(), M=flat.reduce((s,p)=>s+p.v,0), cap=Math.max(...widths);
  const shells=1+Math.floor(Math.log2(cap));
  const debt=Object.fromEntries(Object.keys(totals).filter(k=>k!=="profiles").map(k=>[k,0]));
  const hist=new Map(),signed=new Map(),gap=new Map(),pos=new Map();
  const add=(mp,k,t)=>mp.set(k,(mp.get(k)||0)+t);
  let equalPhysical=0;
  for(const p of flat) {
    add(pos,p.x,p.v);
    for(const q of flat){
      if(p.a!==q.a){
        add(gap,p.x-q.x,p.v*q.v);
        if(p.x===q.x)equalPhysical+=p.v*q.v;
      }
      for(const r of flat){
        const v=p.v*q.v*r.v, at=p.x+q.x+r.x;
        if(!hist.has(at))hist.set(at,[]);
        hist.get(at).push({a:[p.a,q.a,r.a],x:[p.x,q.x,r.x],v});
        if(p.a!==q.a&&p.a!==r.a&&q.a!==r.a)add(signed,p.x+q.x-r.x,v);
      }
    }
  }
  const ternary=Math.max(0,...Array.from(hist.values(),rr=>rr.reduce((x,y)=>x+y.v,0)),...signed.values());
  const binary=Math.max(0,...gap.values());
  if(ternary>78*shells*L**3 || binary>18*shells*L**2 || equalPhysical>5*shells*L**2)
    throw Error("largest-width estimate");
  for(const rows of hist.values()) {
    for(const p of rows)for(const q of rows){
      const v=p.v*q.v;
      if((new Set(p.a)).size<3||(new Set(q.a)).size<3){debt.sharedInside+=v;continue;}
      const overlap=p.a.filter(i=>q.a.includes(i)).length;
      if(overlap===1)debt.oneShared+=v;
      else if(overlap===2)debt.twoShared+=v;
      else if(overlap===3)debt.threeShared+=v;
      else if(new Set([...p.x,...q.x]).size<6)debt.samePhysical+=v;
      else debt.good+=v;
    }
  }
  // The constants count ordered choices of slots and use sum of each
  // anchor's option weights at most L, in this specific partial-profile audit.
  if(!Object.values(debt).every(Number.isSafeInteger)||!Number.isSafeInteger(M**6))throw Error("inexact integer");
  const K=Math.min(...widths);
  if(debt.sharedInside>6*(L*M)*M*ternary)throw Error("same-side anchor");
  if(debt.oneShared>9*(L*M)*M*ternary)throw Error("one shared anchor");
  if(debt.twoShared>18*(L*M)**2*binary)throw Error("two shared anchors");
  if(K*debt.threeShared>6*M**3*L**3)throw Error("three shared anchors");
  if(debt.samePhysical>15*equalPhysical*M*ternary)throw Error("physical overlap");
  for(const name of Object.keys(debt))if(debt[name]>0)totals[name]++;
  totals.profiles++;
}
for(let t=0;t<14;t++)run(Array.from({length:7},()=>[1,2,3,4,6,8][(rng()>>>16)%6]));
if(Object.entries(totals).some(([k,v])=>v===0))throw Error("untested case");
console.log(JSON.stringify({scale:L,donor:origin,donorUnorderedTriples:triples.size,...totals},null,2));
