"use strict";

// Integer weights are exact clone multiplicities. No floating-point norm or
// asymptotic estimate enters these finite inequalities.
function audit(weights) {
  const n=weights.length, sites=weights.map((_,i)=>i+1).filter(x=>weights[x-1]>0);
  const W=weights.reduce((a,b)=>a+b,0), l2=weights.reduce((a,b)=>a+b*b,0);
  function histogram(signs) {
    let counts=new Map([[0,1]]);
    for (const s of signs){
      const next=new Map();
      for(const [t,c] of counts)for(const a of sites){
        const at=t+s*a;
        next.set(at,(next.get(at)||0)+c*weights[a-1]);
      }
      counts=next;
    }
    return counts;
  }
  const unsigned=histogram([1,1,1]), signed=histogram([1,1,-1]);
  const K3=Math.max(0,...unsigned.values(),...signed.values());
  const K2=Math.max(0,...histogram([1,1]).values(),...histogram([1,-1]).values());
  const T=Array.from(unsigned.values()).reduce((s,x)=>s+x*x,0);
  let edge=0,ordered=0,edges=0;
  const degrees=Array.from({length:7},()=>new Map());
  function check(a) {
    let partitions=0;
    const total=a.reduce((s,x)=>s+x,0);
    for(let i=0;i<6;i++)for(let j=i+1;j<6;j++)for(let k=j+1;k<6;k++)
      if(2*(a[i]+a[j]+a[k])===total)partitions++;
    if(!partitions)return;
    const mult=a.reduce((s,x)=>s*weights[x-1],1);
    edge+=mult;ordered+=partitions*36*mult;edges++;
    for(let mask=1;mask<64;mask++){
      const fixed=a.filter((_,i)=>mask>>i&1);
      const key=fixed.join(",");
      const delta=mult/fixed.reduce((s,x)=>s*weights[x-1],1);
      const D=degrees[fixed.length];
      D.set(key,(D.get(key)||0)+delta);
    }
  }
  function visit(a,i){if(a.length===6){check(a);return;}
    for(let j=i;j<sites.length;j++)visit(a.concat(sites[j]),j+1);}
  visit([],0);
  if(3*n*T<W**6 || T-ordered>15*l2*W*K3 || ordered>720*edge)throw Error("supersaturation");
  const cap=[0,W*W*K3,W*K3,K3,K2,Math.max(0,...weights),1];
  for(let j=1;j<=6;j++)if(Math.max(0,...degrees[j].values())>720*cap[j])throw Error("codegree");
  return {edges,edge,ordered,T,defect:T-ordered};
}
let cases=0,distinct=0,orderedComparisons=0;
function record(xs){
  const a=audit(xs);cases++;distinct+=a.edges;orderedComparisons+=a.ordered;
}
for(let mask=0;mask<1024;mask++)record(Array.from({length:10},(_,i)=>(mask>>i)&1));
let state=48041;
function rand(){state=(Math.imul(state,1664525)+1013904223)>>>0;return state;}
for(let trial=0;trial<250;trial++)record(Array.from({length:12},()=>((rand()>>>16)%5)));
const dense=audit(Array(14).fill(1));
console.log(JSON.stringify({cases,distinctSixSiteSupports:distinct,orderedDistinctComparisons:orderedComparisons,denseFourteen:dense},null,2));
