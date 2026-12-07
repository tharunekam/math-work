// Node 18+. Exact finite tests of all orders in the weighted scale ledger and
// of prefix-safe nested removal of primitive repeated-summand collisions.
"use strict";
function demand(ok,m){if(!ok)throw Error(m);}
function partitions(k,last=1){
  if(k===0)return [[]];const out=[];
  for(let x=last;x<=k;++x)for(const rest of partitions(k-x,x))out.push([x,...rest]);return out;
}
function ledger(){
  let tested=0,equations=0;
  for(let h=3;h<=120;++h)for(let r=3;r<=2*h;++r){
    const b=2*h-4,cs=[-b,-2*b];
    for(let i=3;i<=r;++i)cs.push(3*i-3*(2*h-1));
    const zeros=cs.filter(t=>!t).length,positive=cs.filter(t=>t>0);
    demand(zeros===Number(r>=2*h-1)&&positive.length===Number(r===2*h),"sign ledger");
    if(r===2*h)demand(positive[0]===3,"final exponent is alpha");
    ++tested;
  }
  for(let h=2;h<=12;++h)for(let size=1;size<=h;++size){
    for(const a of partitions(size))for(const b of partitions(size)){
      const coeff=a.concat(b.map(x=>-x));
      demand(coeff.every(x=>x!==0&&Math.abs(x)<=h)&&coeff.length<=2*h&&coeff.reduce((s,t)=>s+t,0)===0,
        "primitive pattern size");
      ++equations;
    }
  }
  return {scaleCoefficientCases:tested,disjointMultiplicityPatterns:equations};
}
function allTuples(A,h){
  const bins=new Map();
  function rec(start,left,sum,tuple){
    if(!left){const xs=bins.get(sum)||[];xs.push(tuple);bins.set(sum,xs);return;}
    for(let j=start;j<A.length;++j)rec(j,left-1,sum+A[j],tuple.concat(j));
  }
  rec(0,h,0,[]);return bins;
}
function purge(A,h){
  const bins=allTuples(A,h),bad=new Set();let collisions=0,proper=0;
  for(const xs of bins.values())for(let i=0;i<xs.length;++i)for(let j=0;j<i;++j){
    const count=Array(A.length).fill(0);
    for(const a of xs[i])++count[a];for(const b of xs[j])--count[b];
    const support=count.map((v,k)=>v?k:-1).filter(k=>k>=0);
    demand(support.length>=2,"different unordered tuples");
    bad.add(Math.max(...support));++collisions;
    if(support.length===2*h)++proper;
  }
  const B=A.filter((_,i)=>!bad.has(i));
  demand([...allTuples(B,h).values()].every(xs=>xs.length===1),"ordinary B_h after purge");
  return {B,collisions,fullDistinct:proper};
}
function nested(){
  let A=[1,5,11,16,21,29,37,54,67,80,91,127,166,223,294,456];
  const stages=[];
  for(let h=2;h<=6;++h){
    const current=[...A], p=purge(A,h); A=p.B;
    for(let i=0;i<=current.length;++i)
      demand(JSON.stringify(purge(current.slice(0,i),h).B)===JSON.stringify(A.filter(x=>i&&x<=current[i-1])),
      "primitive cancellation keeps prefix deletion local");
    stages.push({h,retained:A.length,inputCollisions:p.collisions,allTwoHSlotsDistinct:p.fullDistinct});
  }
  return stages;
}
function run(){return {arithmetic:ledger(),nestedFiniteReplay:nested()};}
console.log(JSON.stringify(run(),null,2));