"use strict";

// All vertex and edge numbers here are zero-based. Edges are grouped by axis,
// then by increasing endpoint having its axis bit clear.
function bits(x) {
  let n=0;
  for (;x;x&=x-1) ++n;
  return n;
}
function orientations() {
  const mask=BigInt("0x6b9e96699ca7d77f69b696695997a4fb69b69669dee96c9b");
  const n=6,N=64,full=63,O=Array(N).fill(0),rows=Array(N).fill(0);
  let e=0;
  for(let i=0;i<n;++i) for(let x=0;x<N;++x) if(!(x&(1<<i))) {
    const retained=Number((mask>>BigInt(e++))&1n);
    const y=x^(1<<i);
    if(retained) {rows[x]|=1<<i;rows[y]|=1<<i;}
    O[(retained^(bits(x)%2))?x:y]|=1<<i;
  }
  const counts=Array.from({length:n},(_,i)=>rows.filter(v=>v&(1<<i)).length/2);
  if(counts.reduce((a,b)=>a+b,0)!==113) throw Error("Q6 edge count");
  for(let x=0;x<N;++x) for(let i=0;i<n;++i) for(let j=0;j<i;++j) {
    const pair=(1<<i)|(1<<j);
    if((rows[x]&pair)===pair && (rows[x^pair]&pair)===pair) throw Error("retained square");
  }
  const indeg=O.map(o=>n-bits(o)),order=O.map((_,i)=>i).filter(i=>!indeg[i]);
  for(let k=0;k<order.length;++k) {
    const x=order[k];
    for(let i=0;i<n;++i) if(O[x]&(1<<i)) {
      const y=x^(1<<i);
      if(--indeg[y]===0) order.push(y);
    }
  }
  if(order.length!==N) throw Error("directed cycle");
  return {O,counts,full};
}
function permutations(a,visit,k=0) {
  if(k===a.length) {visit(a);return;}
  for(let j=k;j<a.length;++j) {
    [a[k],a[j]]=[a[j],a[k]];
    permutations(a,visit,k+1);
    [a[k],a[j]]=[a[j],a[k]];
  }
}
function descendants(out,x) {
  const reached=new Set([x]);
  for(const v of reached) for(let i=0;i<6;++i)
    if(out[v]&(1<<i)) reached.add(v^(1<<i));
  return [...reached];
}
function matching(odd,adj) {
  const mate=Array(64).fill(-1);
  function augment(x,seen) {
    for(const y of adj[x]) {
      if(seen[y]) continue;
      seen[y]=1;
      if(mate[y]<0 || augment(mate[y],seen)) {mate[y]=x;return true;}
    }
    return false;
  }
  return odd.filter(x=>augment(x,new Uint8Array(64))).length;
}
function tally(hist,k) {hist[k]=(hist[k]||0)+1;}
function main() {
  const {O,counts,full}=orientations();
  const parity=O.map((_,x)=>bits(x)%2),odd=O.map((_,i)=>i).filter(i=>parity[i]);
  const reverse=O.map(v=>full^v),lo=O.map((_,x)=>descendants(O,x));
  const reach=[lo,reverse.map((_,x)=>descendants(reverse,x))];
  const agree={},direct={},closure={};
  let placements=0;
  permutations([0,1,2,3,4,5],p=>{
    const perm=O.map((_,x)=>p.reduce((v,j,i)=>v|(((x>>i)&1)<<j),0));
    const inv=new Array(64);
    perm.forEach((x,i)=>inv[x]=i);
    for(let t=0;t<64;++t) {
      ++placements;
      const H=O.map((_,x)=>inv[O[perm[x]^t]^(parity[t]?full:0)]);
      // An odd member of B forces every adjacent even site on which
      // the two original orientations agree.
      const first=O.map((v,x)=>p.map((_,i)=>i).filter(i=>!((v^H[x])&(1<<i)))
                                   .map(i=>x^(1<<i)));
      let m=matching(odd,first);
      tally(agree,m);
      if(m===32) continue;
      const D=O.map((v,x)=>{
        const up=new Set(reach[parity[t]][perm[x]^t].map(z=>inv[z^t]));
        const out=lo[x].filter(y=>up.has(y));
        if(parity[x]) for(let i=0;i<6;++i)
          if(!((v|H[x])&(1<<i))) out.push(x^(1<<i));
        return out;
      });
      m=matching(odd,D.map(a=>a.filter(y=>!parity[y])));
      tally(direct,m);
      if(m===32) continue;
      const implied=D.map((_,x)=>{
        const seen=new Set([x]);
        for(const y of seen) for(const z of D[y]) seen.add(z);
        return [...seen].filter(y=>!parity[y]);
      });
      m=matching(odd,implied);
      tally(closure,m);
      if(m!==32) throw Error("unresolved placement");
    }
  });
  console.log(JSON.stringify({baseRows:counts,placements,agreementMatching:agree,
    directImplicationMatching:direct,transitiveImplicationMatching:closure,
    tightMaximumRungs:32,tightMaximumEdges:258},null,2));
}
main();
