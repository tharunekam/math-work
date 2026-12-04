"use strict";
// Exact finite incidence replay for the signed-packing review.
// Reproduce with: node -e 'console.log(JSON.stringify(require("./signed-packing-replay.js")(),null,2))'
module.exports = function packingReplay() {
  const pop = x => {let n=0; while(x){x &= x-1; n++;} return n;};
  const bits = (x,n) => Array.from({length:n},(_,i)=>i).filter(i=>((x>>>i)&1)!==0);
  const fail = (claim, data) => { throw Error(claim+": "+JSON.stringify(data)); };
  let families=0, blocks=0, mixedTriples=0, pairChecks=0, prunings=0;
  let minDeficitRatio = null;
  function audit(n, F, labels) {
    const C = Array.from({length:n},()=>Array(n).fill(0));
    const w = Array(n).fill(0);
    const dp = Array(n).fill(0), dm = Array(n).fill(0);
    const deltaPair = Array.from({length:n},()=>Array.from({length:n},()=>[0,0,0,0]));
    const covered = new Set();
    const blockIncidences = Array(n).fill(0);
    const contains = (e,p,q) => (e.p&p)===p && (e.q&q)===q;
    let shift;
    for (let z=0;z<F.length;z++) {
      const e=F[z];
      for(let y=0;y<z;y++) if(pop(e.p&F[y].p)+pop(e.q&F[y].q)>2) fail("packing",[n,z,y]);
      const vals = labels.map((_,i)=>((e.p>>>i)&1)-((e.q>>>i)&1));
      const s=vals.reduce((v,x,i)=>v+x*labels[i],0);
      if(shift!==undefined && shift!==s) fail("common shift",[n,shift,s]);
      shift=s;
      for(let i=0;i<n;i++) {
        w[i]+=vals[i]; blockIncidences[i]+=Math.abs(vals[i]);
        for(let j=0;j<n;j++) C[i][j]+=vals[i]*vals[j];
      }
    }
    let uncovered=0;
    for(let i=0;i<n;i++) for(let j=i+1;j<n;j++) for(let k=0;k<n;k++) if(k!==i&&k!==j) {
      for(const [p,q] of [[(1<<i)|(1<<j),1<<k],[1<<k,(1<<i)|(1<<j)]]) {
        let ct=0; for(const e of F) if(contains(e,p,q))ct++;
        if(ct>1) fail("mixed triple multiple cover",[n,p,q,ct]);
        if(ct===1){covered.add(p+":"+q);continue;}
        uncovered++;
        const plus=bits(p,n), minus=bits(q,n), ids=plus.concat(minus);
        for(const v of plus) dp[v]++;
        for(const v of minus) dm[v]++;
        for(const a of ids) for(const b of ids) if(a!==b) {
          const sa=((p>>>a)&1)?0:1, sb=((p>>>b)&1)?0:1;
          deltaPair[a][b][2*sa+sb]++;
        }
      }
    }
    const delta=dp.map((v,i)=>v+dm[i]);
    const capacity=n*(n-1)*(n-2);
    if(covered.size!==18*F.length || capacity-covered.size!==uncovered) fail("global deficit",[n,F.length,uncovered]);
    if(delta.reduce((a,b)=>a+b,0)!==3*uncovered) fail("degree deficit",[n]);
    for(let i=0;i<n;i++) {
      if(9*C[i][i]+delta[i]!==3*(n-1)*(n-2)) fail("diagonal",[n,i]);
      if(9*w[i]!==dm[i]-dp[i]) fail("signed mean",[n,i]);
      let pairDelta=0, rowError36=4*delta[i];
      for(let j=0;j<n;j++)if(j!==i) {
        const [pp,pm,mp,mm]=deltaPair[i][j];
        pairDelta+=pp+pm+mp+mm;
        if(12*C[i][j]!==-4*(n-2)-4*(pp+mm)+3*(pm+mp)) fail("off diagonal",[n,i,j]);
        rowError36+=Math.abs(-12*(pp+mm)+9*(pm+mp));
        let co=0; for(const e of F) if(((e.p|e.q)>>>i&1)&&((e.p|e.q)>>>j&1)) co++;
        if(3*co>5*(n-2)) fail("pair incidence upper",[n,i,j,co]);
        pairChecks++;
      }
      if(pairDelta!==2*delta[i])fail("pair deficit double count",[n,i]);
      if(rowError36>28*delta[i])fail("row absolute error",[n,i,rowError36,delta[i]]);
    }
    const meanSum=labels.reduce((a,b)=>a+b,0);
    const x=labels.map(v=>n*v-meanSum);
    let quad=0,dot=0;
    for(let i=0;i<n;i++){dot+=w[i]*x[i]; for(let j=0;j<n;j++)quad+=x[i]*C[i][j]*x[j];}
    if(F.length*quad!==dot*dot) fail("centered covariance zero",[n,F.length,quad,dot]);
    if(F.length>0 && !minDeficitRatio || F.length>0 && uncovered/capacity<minDeficitRatio.ratio)
      minDeficitRatio={n,members:F.length,uncovered,capacity,ratio:uncovered/capacity};
    return {delta,F,blockIncidences,uncovered};
  }
  for(let n=6;n<=12;n++){
    const triples=[];
    for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)for(let k=j+1;k<n;k++) triples.push({mask:(1<<i)|(1<<j)|(1<<k),sum:i+j+k});
    const byShift=new Map();
    for(const p of triples)for(const q of triples)if(!(p.mask&q.mask)){
      const t=p.sum-q.sum;
      if(!byShift.has(t))byShift.set(t,[]);
      byShift.get(t).push({p:p.mask,q:q.mask});
    }
    for(const [t,candidates] of byShift)for(let pass=0;pass<3;pass++){
      const order=candidates.slice();
      if(pass===1)order.reverse();
      if(pass===2)order.sort((a,b)=>((a.p*1664525+a.q*1013904223)>>>0)-((b.p*1664525+b.q*1013904223)>>>0));
      const F=[];
      for(const e of order) if(F.every(f=>pop(e.p&f.p)+pop(e.q&f.q)<=2))F.push(e);
      const labels=Array.from({length:n},(_,i)=>i);
      const original=audit(n,F,labels);
      families++; blocks+=F.length; mixedTriples+=n*(n-1)*(n-2);
      for(const B of [[0],[1,n-1],Array.from({length:n},(_,i)=>i).filter(i=>i%3===0)]){
        const U=labels.filter(i=>!B.includes(i));
        const kept=F.filter(e=>B.every(i=>!(((e.p|e.q)>>>i)&1)));
        const remap=e=>({p:U.reduce((s,v,i)=>s|(((e.p>>>v)&1)<<i),0),q:U.reduce((s,v,i)=>s|(((e.q>>>v)&1)<<i),0)});
        const pruned=audit(U.length,kept.map(remap),U);
        for(let z=0;z<U.length;z++){
          const i=U[z];
          const removed=F.filter(e=>(((e.p|e.q)>>>i)&1)&&!kept.includes(e)).length;
          if(pruned.delta[z]>original.delta[i]+9*removed)fail("pruning exact loss",[n,t,pass,B,i]);
          if(pruned.delta[z]>original.delta[i]+15*(n-2)*B.length)fail("pruning pair loss",[n,t,pass,B,i]);
        }
        prunings++;
      }
    }
  }
  return {families,blocks,mixedTripleUniverseInstances:mixedTriples,pairChecks,prunings,minDeficitRatio,
    failed:0,scope:"Exact integer incidence/matrix/pruning replay on greedy signed packings of arithmetic real labels; not a proof or numerical validation of the universal gap."};
};
