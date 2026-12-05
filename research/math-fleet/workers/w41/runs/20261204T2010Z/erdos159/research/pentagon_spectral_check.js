"use strict";

// Run with node pentagon_spectral_check.js. The certificate arithmetic uses BigInt.
function graph(n, pairs) {
  const neighbors = Array.from({length:n}, () => new Set());
  for (const [u,v] of pairs) {
    if (u === v) throw new Error("loop");
    neighbors[u].add(v);
    neighbors[v].add(u);
  }
  return neighbors;
}
function edges(g) {
  return g.flatMap((row,u) => [...row].filter(v => u<v).map(v => [u,v]));
}
function invariant(test, message) {
  if (!test) throw new Error(message);
}
function countCycles(g) {
  let cycles = [];
  for (let s=0;s<g.length;s++) {
    const path=[s];
    function visit() {
      const u=path[path.length-1];
      if (path.length===5) {
        if (g[u].has(s) && path[1]<u) cycles.push(path.slice());
        return;
      }
      for (const v of g[u]) {
        if (v<=s || path.includes(v)) continue;
        path.push(v);
        visit();
        path.pop();
      }
    }
    visit();
  }
  return cycles;
}
function c4free(g) {
  for (let u=0;u<g.length;u++) {
    const seen=new Set();
    for (const v of g[u]) for (const x of g[v]) {
      if (x===u) continue;
      if (seen.has(x)) return false;
      seen.add(x);
    }
  }
  return true;
}
function edgeKey(u,v) {
  return Math.min(u,v)+","+Math.max(u,v);
}
function cycleEdges(c) {
  return c.map((v,i) => edgeKey(v,c[(i+1)%5]));
}
function model(g) {
  const cycles=countCycles(g), load=new Map(edges(g).map(([u,v])=>[edgeKey(u,v),0]));
  for (const c of cycles) for (const e of cycleEdges(c)) load.set(e,load.get(e)+1);
  return {cycles,load};
}
function components(g) {
  const seen=new Set(), result=[];
  for(let s=0;s<g.length;s++) {
    if(seen.has(s)||g[s].size===0) continue;
    const q=[s];seen.add(s);
    for(let j=0;j<q.length;j++) for(const v of g[q[j]]) if(!seen.has(v)) {
      q.push(v);seen.add(v);
    }
    result.push(q.sort((a,b)=>a-b));
  }
  return result;
}
function induced(g,vs) {
  const relabel=new Map(vs.map((v,i)=>[v,i]));
  return graph(vs.length,edges(g).filter(([x,y])=>relabel.has(x)&&relabel.has(y))
    .map(([x,y])=>[relabel.get(x),relabel.get(y)]));
}
function peel(g,L) {
  const h=graph(g.length,edges(g)), removed=[];
  while(true) {
    const {load}=model(h);
    const e=[...load.entries()].find(([,k])=>k<L);
    if(!e) return {h,removed};
    const [u,v]=e[0].split(",").map(Number);
    removed.push([u,v,e[1]]);h[u].delete(v);h[v].delete(u);
  }
}
function conductance(g) {
  // Gray-code subset enumeration with exact boundary and volumes.
  const n=g.length, total=g.reduce((s,row)=>s+row.size,0);
  let prev=0, vol=0, boundary=0, p=1,q=1;
  invariant(n<=20,"fixture exceeds exhaustive cut limit");
  for(let i=1;i<2**n;i++) {
    const mask=i^(i>>1), bit=31-Math.clz32(prev^mask);
    let inside=0;for(const v of g[bit]) if(prev & (1<<v)) inside++;
    const sign=(mask & (1<<bit)) ? 1 : -1;
    boundary+=sign*(g[bit].size-2*inside);vol+=sign*g[bit].size;
    const small=Math.min(vol,total-vol);
    if(small>0 && boundary*q<p*small){p=boundary;q=small;}
    prev=mask;
  }
  invariant(p>0,"graph must be connected");return [p,q];
}
function positiveDefinite(matrix) {
  // Bareiss elimination without pivoting. Positive leading principal minors
  // certify positive definiteness for these real symmetric matrices.
  const a=matrix.map(row=>row.slice());let den=1n;
  for(let k=0;k<a.length;k++){
    const pivot=a[k][k];if(pivot<=0n) return false;
    for(let i=k+1;i<a.length;i++) for(let j=k+1;j<a.length;j++){
      const num=pivot*a[i][j]-a[i][k]*a[k][j];
      invariant(num%den===0n,"inexact determinant division");a[i][j]=num/den;
    }
    den=pivot;
  }
  return true;
}
function normalizedCertificate(g,loadWeights,signless,num,den) {
  const n=g.length, w=(x,y)=>BigInt(loadWeights ? (loadWeights.get(edgeKey(x,y))||0) : +g[x].has(y));
  const deg=g.map((row,x)=>[...row].reduce((t,y)=>t+w(x,y),0n)), vol=deg.reduce((s,d)=>s+d,0n);
  // For the ordinary gap set f(last)=0 and subtract the translation-minimized mass.
  const N=signless?n:n-1;
  const matrix=Array.from({length:N},(_,x)=>Array.from({length:N},(_,y)=>{
    const d=x===y?deg[x]:0n;
    if(signless) return den*(d+w(x,y))-num*d;
    return den*vol*(d-w(x,y))-num*(vol*d-deg[x]*deg[y]);
  }));
  invariant(positiveDefinite(matrix),"spectral inequality failed");
}
function small(name,ambient) {
  invariant(c4free(ambient),"four-cycle");
  const init=model(ambient), lambda=Math.max(...init.load.values());
  const {h,removed}=peel(ambient,1), parts=components(h);
  invariant(parts.length===1,"fixture must leave a single supported component");
  const F=induced(h,parts[0]),J=induced(ambient,parts[0]),[p,q]=conductance(F);
  const low=Math.min(...F.map(r=>r.size)),hi=Math.max(...J.map(r=>r.size));
  const {load}=model(F);const L=Math.min(...load.values()), la=Math.max(...load.values());
  normalizedCertificate(F,null,false,BigInt(p*p),BigInt(2*q*q));
  normalizedCertificate(F,null,true,BigInt(L),BigInt(6*la));
  normalizedCertificate(F,load,true,1n,6n);
  normalizedCertificate(J,null,false,BigInt(p*p*low),BigInt(2*q*q*hi));
  normalizedCertificate(J,null,true,BigInt(L*low),BigInt(6*lambda*hi));
  return {name,order:F.length,pentagons:init.cycles.length,loads:[L,la],
    restored_edges:edges(J).length-edges(F).length,removed_edges:removed.length,
    conductance_fraction:[p,q],positive_definiteness_checks:5};
}
function cycleGraph(n) {return graph(n,Array.from({length:n},(_,i)=>[i,(i+1)%n]));}
function petersen() {
  const e=[];for(let i=0;i<5;i++)e.push([i,(i+1)%5],[i,i+5],[i+5,5+(i+2)%5]);return graph(10,e);
}
function necklace() {
  // Three pentagons with distance-six endpoints; their new edge is unsupported.
  const e=[];for (const c of [[0,1,2,3,4],[2,5,6,7,8],[6,9,10,11,12]]) {
    c.forEach((x,i)=>e.push([x,c[(i+1)%5]]));
  }
  e.push([0,10],[6,13]);return graph(14,e);
}
function polarity(q) {
  const p=[];for(let x=0;x<q;x++)for(let y=0;y<q;y++)p.push([1,x,y]);
  for(let x=0;x<q;x++)p.push([0,1,x]);p.push([0,0,1]);
  const e=[];for(let i=0;i<p.length;i++)for(let j=0;j<i;j++) {
    if(p[i].reduce((s,v,k)=>s+v*p[j][k],0)%q===0)e.push([i,j]);
  }
  return graph(p.length,e);
}
function big() {
  const seed=polarity(11),n=seed.length,e=edges(seed);
  const off=n, a=2*n,b=a+1,c=b+1,leaf=c+1;
  const all=[...e,...e.map(([x,y])=>[off+x,off+y]),[0,off],[0,a],[a,b],[b,c],[c,off],[1,leaf]];
  const g=graph(leaf+1,all);invariant(c4free(g),"large graph has a four-cycle");
  const m=edges(g).length,{cycles,load}=model(g),P=cycles.length,Λ=Math.max(...load.values());
  const B=Math.ceil(Math.log2(2*m)),L=Math.floor(P/(4*m));
  const side=new Set(Array.from({length:n},(_,i)=>i).concat([a,b,leaf]));
  const boundary=edges(g).filter(([u,v])=>side.has(u)!==side.has(v));
  const vol=[...side].reduce((t,v)=>t+g[v].size,0),smallVol=Math.min(vol,2*m-vol);
  invariant(L>=1 && boundary.length*8*Λ*m*B < P*smallVol,"split does not meet the prescribed threshold");
  const cutKeys=new Set(boundary.map(([u,v])=>edgeKey(u,v)));
  const cut=graph(g.length,edges(g).filter(([u,v])=>!cutKeys.has(edgeKey(u,v))));
  const destroyed=cycles.filter(c=>cycleEdges(c).some(e=>cutKeys.has(e))).length;
  const {h,removed}=peel(cut,L),parts=components(h);
  invariant(parts.length===2 && parts.every(v=>v.length===n),"unexpected terminal components");
  const survivors=parts.map(v=>model(induced(h,v)).cycles.length).reduce((s,v)=>s+v,0);
  invariant(2*survivors>=P && P-survivors===destroyed+removed.reduce((s,r)=>s+r[2],0),"cycle charging");
  for(const vs of parts){
    const F=induced(h,vs),Δ=Math.max(...F.map(row=>row.size));
    // Diameter two implies boundary/minimum volume ≥ n/(4Δ²).
    // Charge crossing pairs by a path of length at most two: a cut edge
    // receives at most 2Δ−1 such paths.
    for(let i=0;i<n;i++)for(let j=0;j<i;j++)invariant(F[i].has(j)||[...F[i]].some(x=>F[x].has(j)),"diameter bound");
    invariant(n*8*Λ*m*B>=4*Δ*Δ*P,"conductance certificate insufficient");
  }
  return {vertices:g.length,edges:m,pentagons:P,largest_load:Λ,threshold:L,
    requested_conductance_fraction:[P,8*Λ*m*B],split_edges:boundary.length,
    split_volume:smallVol,pentagons_charged_to_split:destroyed,weak_deletions:removed.length,
    surviving_pentagons:survivors,component_orders:parts.map(v=>v.length)};
}
const report={small:[small("pentagon",cycleGraph(5)),small("Petersen",petersen()),
  small("necklace with restored edge",necklace()),small("polarity 3",polarity(3))],large:big()};
console.log(JSON.stringify(report,null,2));
