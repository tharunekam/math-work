// Node 18+. Finite, exhaustion-based checks of the option hypergraph used for
// IndependentJitterOfEveryB3Donor.md. The probability theorem is asymptotic.
"use strict";
function insist(x,s){if(!x)throw Error(s);}
function isB3(A){
  const T=new Set();for(let i=0;i<A.length;++i)for(let j=0;j<=i;++j)for(let k=0;k<=j;++k){
    const s=A[i]+A[j]+A[k];if(T.has(s))return false;T.add(s);
  }return true;
}
function greedy(n){
  const A=[0];for(let x=1;A.length<n;++x)if(isB3([...A,x]))A.push(x);
  return A;
}
function pop(m){let c=0;for(;m;m&=m-1)++c;return c;}
function placements(A,options){
  const n=A.length,vals=Array(n),hist={},stats={assignments:0,withSixSiteCollision:0,
    fullDistinctAndB3:0,withRepeatedPhysicalValue:0,maximumSixSiteFreeSize:hist};
  function visit(i){
    if(i<n){for(const d of options){vals[i]=A[i]+d;visit(i+1);}return;}
    ++stats.assignments;
    const B=[...new Set(vals)];
    if(B.length<n)++stats.withRepeatedPhysicalValue;
    if(B.length===n&&isB3(B))++stats.fullDistinctAndB3;
    const bins=new Map(),forbidden=new Set();
    for(let h=0;h<B.length;++h)for(let j=0;j<h;++j)for(let k=0;k<j;++k){
      const s=B[h]+B[j]+B[k],m=(1<<h)|(1<<j)|(1<<k);
      const list=bins.get(s)||[];
      for(const l of list)if(!(l&m))forbidden.add(l|m);
      list.push(m);bins.set(s,list);
    }
    if(forbidden.size)++stats.withSixSiteCollision;
    let max=0;
    for(let m=0;m<1<<B.length;++m){
      const c=pop(m);if(c<=max)continue;
      if([...forbidden].every(e=>(m&e)!==e))max=c;
    }
    hist[max]=(hist[max]||0)+1;
  }visit(0);return stats;
}
function supportAudit(A,D,filter){
  const cells=[];for(let i=0;i<A.length;++i)for(let k=0;k<D.length;++k)
    if(filter(i,k))cells.push({a:i,x:A[i]+D[k]});
  const q=D.length,S=cells.length/q,buckets=new Map(),plus=new Map(),signed=new Map();
  let equalPhysicalDistinctAnchor=0;
  for(const a of cells)for(const b of cells){
    if(a.a!==b.a&&a.x===b.x)++equalPhysicalDistinctAnchor;
    for(const c of cells){
      const key=a.x+b.x+c.x,list=buckets.get(key)||[];
      list.push([a,b,c]);buckets.set(key,list);
      if(new Set([a.a,b.a,c.a]).size===3){
        plus.set(key,1+(plus.get(key)||0));const t=a.x+b.x-c.x;
        signed.set(t,1+(signed.get(t)||0));
      }
    }
  }
  insist(equalPhysicalDistinctAnchor<=q*q,"distinct-anchor equal-position bound");
  insist(Math.max(0,...plus.values())<=6*q**3&&Math.max(0,...signed.values())<=2*q**3,"triple caps");
  const bins={sameSideAnchor:0,oneShared:0,twoShared:0,threeShared:0,physicalCoincidence:0,valid:0};
  let raw=0;
  for(const list of buckets.values())for(const l of list)for(const r of list){
    ++raw;
    const la=l.map(c=>c.a),ra=r.map(c=>c.a),ls=new Set(la),rs=new Set(ra);
    if(ls.size<3||rs.size<3){++bins.sameSideAnchor;continue;}
    const common=la.filter(a=>rs.has(a)).length;
    if(common){++bins[["","oneShared","twoShared","threeShared"][common]];continue;}
    if(new Set([...l,...r].map(c=>c.x)).size<6)++bins.physicalCoincidence;else ++bins.valid;
  }
  insist(Object.values(bins).reduce((a,b)=>a+b,0)===raw,"partition of discarded configurations");
  insist(bins.threeShared/q**6<=6*S**3/q+1e-9,"all-three shared anchor cost");
  return {cells:cells.length,rawEqualities:raw,classes:bins};
}
function run(){
  const A=[1,49,72,76,160,161,176],D=[0,1,2];insist(isB3(A),"unperturbed donor");const all=placements(A,D),spaced=placements(A.slice(0,6).map(x=>12*x),D);
  insist(spaced.fullDistinctAndB3===spaced.assignments,"robust spaced donor");
  return {input:A,ordinaryOffsetExperiment:all,scaledOffsetExperiment:spaced,
    collisionPartitions:[supportAudit(A,D,()=>true),
      supportAudit(greedy(6),[-7,-1,0,4,13],(i,k)=>(2*i+k)%5!==0)]};
}
console.log(JSON.stringify(run(),null,2));