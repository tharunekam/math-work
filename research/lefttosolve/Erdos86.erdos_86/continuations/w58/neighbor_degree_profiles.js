"use strict";
// node neighbor_degree_profiles.js
// Axis-major lower-endpoint enumeration is not needed: an edge has key
// (vertex with its direction bit cleared)*n + direction.
function check(ok, context) { if (!ok) throw Error(JSON.stringify(context)); }
function cube(n) {
  const N=2**n, edge=(x,i)=>(x&~(1<<i))*n+i, edges=[], faces=[];
  for(let x=0;x<N;++x) for(let i=0;i<n;++i) if(!(x&(1<<i))) {
    edges.push(edge(x,i));
    for(let j=i+1;j<n;++j) if(!(x&(1<<j)))
      faces.push([edge(x,i),edge(x,j),edge(x^(1<<i),j),edge(x^(1<<j),i)]);
  }
  return {n,N,edge,edges,faces};
}
function profiles(n,d,max=n) {
  if(!d) return [[]];
  const out=[];
  for(let h=1;h<=max;++h) for(const tail of profiles(n,d-1,h)) out.push([h,...tail]);
  return out;
}
function hall(p,n) {
  let cum=0;
  for(let i=0;i<p.length;++i) {
    cum+=n-p[i]; if(cum<i*(i+1)/2) return false;
  }
  return true;
}
function realize(Q,p) {
  const {n,edge}=Q,d=p.length,cap=p.map(h=>n-h),slots=[],pairs=[];
  for(let i=0;i<d;++i) for(let j=0;j<cap[i];++j) slots.push(i);
  for(let i=0;i<d;++i) for(let j=i+1;j<d;++j) pairs.push([i,j]);
  const match=slots.map(()=>-1);
  function augment(k,seen) {
    for(let j=0;j<slots.length;++j) if(!seen[j]&&pairs[k].includes(slots[j])) {
      seen[j]=true;
      if(match[j]<0||augment(match[j],seen)){match[j]=k;return true;}
    }
    return false;
  }
  for(let k=0;k<pairs.length;++k) if(!augment(k,[])) return null;
  const omit=Array.from({length:d},()=>new Set());
  for(let z=0;z<match.length;++z) if(match[z]>=0) {
    const [i,j]=pairs[match[z]], a=slots[z];
    omit[a].add(a===i?j:i);
  }
  const E=new Set();
  for(let i=0;i<d;++i) {
    E.add(edge(0,i));
    for(let j=0;j<n && omit[i].size<cap[i];++j) if(j!==i) omit[i].add(j);
    check(omit[i].size===cap[i],{p,i,cap,omit:[...omit[i]]});
    for(let j=0;j<n;++j) if(j!==i&&!omit[i].has(j)) E.add(edge(1<<i,j));
  }
  return E;
}
function decode(Q,E,x) {
  const {n,edge}=Q,out=[];
  for(let i=0;i<n;++i) if(E.has(edge(x,i))) {
    const y=x^(1<<i); let dy=0;
    for(let j=0;j<n;++j) dy+=+E.has(edge(y,j));
    out.push(dy);
  }
  return out.sort((a,b)=>b-a);
}
function optimalStar(Q,p,E) {
  const {n,edge}=Q,d=p.length,k=n-d,F=new Set(),keep=p.map(h=>Math.min(h-1,k)); let cursor=0;
  for(let i=0;i<d;++i){
    F.add(edge(0,i));
    let need=p[i]-1-keep[i];
    for(let j=0;j<d&&need>0;++j) if(j!==i&&E.has(edge(1<<i,j))) {
      F.add(edge(1<<i,j)); --need;
    }
    check(need===0,{p,i,need});
    for(let q=0;q<keep[i];++q) F.add(edge(1<<i,d+(cursor+q)%k));
    cursor+=keep[i];
  }
  for(let j=d;j<n;++j) for(let q=0;q<n;++q) if(q!==j)F.add(edge(1<<j,q));
  return F;
}
function bestCompetitor(Q,E,d){
  const {n,edge}=Q;let best=-1;
  for(let mask=1<<d;mask<1<<n;++mask) {
    let count=0,yes=true;
    for(let i=0;i<n&&yes;++i) if((mask>>i)&1) {
      ++count;
      for(let j=i+1;j<n;++j) if(((mask>>j)&1)&&E.has(edge(1<<i,j))&&E.has(edge(1<<j,i))) {
        yes=false;break;
      }
    }
    if(yes&&count>best)best=count;
  }
  return best;
}
function checkHinges(Q,p) {
  let eq=0;
  for(let a=0;a<=Q.n;++a){
    const left=p.reduce((s,d)=>s+Math.max(d-a,0),0);
    let right=0; for(let j=0;j<p.length;++j) right+=Math.max(Q.n-j-a,0);
    check(left<=right,{n:Q.n,p,a,left,right}); eq+=+(left===right);
  }
  return eq;
}
const report={profiles:[],graphs:[],independentGap:[]};
for(let n=0;n<=8;++n){
  const Q=cube(n); let checked=0,feasible=0,realizedFaces=0,hinges=0,hingeEqual=0,starOptimal=0,starUnique=0,compared=0;
  for(let d=0;d<=n;++d) for(const p of profiles(n,d)){
    ++checked; const yes=hall(p,n),E=realize(Q,p);
    check(!!E===yes,{n,p,yes});
    if(!yes)continue;
    ++feasible;
    for(const f of Q.faces) check(!f.every(e=>E.has(e)),{n,p,face:f});
    realizedFaces+=Q.faces.length;
    check(JSON.stringify(decode(Q,E,0))===JSON.stringify(p),{n,p,got:decode(Q,E,0)});
    hingeEqual+=checkHinges(Q,p); hinges+=n+1;
    const G=optimalStar(Q,p,E);
    check(Q.faces.every(f=>!f.every(e=>G.has(e)))&&decode(Q,G,0).join(',')===p.join(','),{starRealization:p,n});
    if(d<n){
      const k=n-d,cap=p.reduce((v,h)=>v+Math.min(h-1,k),0),want=Math.floor(cap/k)-1;
      check(d-bestCompetitor(Q,G,d)===want,{n,p,want});
      ++compared;starOptimal+=+(want>=0);starUnique+=+(want>0);
    } else {++starOptimal;++starUnique;}
  }
  report.profiles.push({n,checked,feasible,baseRealizedFaces:realizedFaces,optimalRealizedFaces:realizedFaces,hinges,hingeEqual,compared,starOptimal,starUnique});
}
for(let n=0;n<=3;++n){
  const Q=cube(n);let accepted=0,roots=0;
  for(let mask=0;mask<2**Q.edges.length;++mask){
    const E=new Set(Q.edges.filter((_,i)=>(mask>>i)&1));
    if(Q.faces.some(f=>f.every(e=>E.has(e)))) continue;
    ++accepted;
    for(let x=0;x<Q.N;++x){const p=decode(Q,E,x);check(hall(p,n),{n,mask,x,p});checkHinges(Q,p);++roots;}
  }
  report.graphs.push({n,accepted,roots});
}
// Independent exhaustive optimization over every radius-two directed edge pattern.
// The lower leaf i is 1<<i; its outward edge towards coordinate j is independent
// of the reverse leaf j's outward edge toward i.
for(let n=1;n<=4;++n) {
  const Q=cube(n),local=[];
  for(let i=0;i<n;++i) for(let j=0;j<n;++j) if(i!==j)local.push(Q.edge(1<<i,j));
  let valid=0,gapProfiles=0;
  for(let d=0;d<n;++d){
    const best=new Map();
    for(let m=0;m<2**local.length;++m){
      const E=new Set(local.filter((_,i)=>(m>>i)&1));for(let i=0;i<d;++i)E.add(Q.edge(0,i));
      if(Q.faces.some(f=>f.every(e=>E.has(e))))continue;
      ++valid;
      const P=decode(Q,E,0),key=P.join(','),gap=d-bestCompetitor(Q,E,d);
      if(!best.has(key)||gap>best.get(key))best.set(key,gap);
    }
    for(const [key,value] of best){
      const P=key===''?[]:key.split(',').map(Number),k=n-d;
      check(Math.floor(P.reduce((a,b)=>a+Math.min(b-1,k),0)/k)-1===value,{n,d,P,value});
      ++gapProfiles;
    }
  }
  report.independentGap.push({n,valid,gapProfiles});
}
// The four-dimensional cubic example in the fleet's axis-major convention.
{
  const Q=cube(4),E=new Set(),mask=0xe7dbe77e;
  let ix=0;for(let i=0;i<4;++i) for(let x=0;x<16;++x) if(!(x&(1<<i))){
    if((mask>>>ix)&1)E.add(Q.edge(x,i));++ix;
  }
  check(Q.faces.every(f=>!f.every(e=>E.has(e))),"Q4 not square-free");
  for(let x=0;x<Q.N;++x)check(decode(Q,E,x).join(",")==="3,3,3",{x,p:decode(Q,E,x)});
  report.thresholdCounterexample={n:4,mask:"e7dbe77e",threshold:3,left:3,right:2,vertices:16};
}
// Tubes: arbitrary square-free core and exactly equal degree throughout its geometric one-neighborhood.
function verifyTube(k,m,baseEdges) {
  const core=cube(k),trans=cube(m),host=cube(k+m),D=Math.floor((2*m+1)/3),E=new Set(),coreDeg=[];
  for(let x=0;x<core.N;++x){
    let deg=0;
    for(let i=0;i<k;++i)if(baseEdges.has(core.edge(x,i))){E.add(host.edge(x,i));++deg;}
    if(deg>D)return null;
    coreDeg.push(deg);
  }
  for(let x=0;x<core.N;++x){
    const d=D-coreDeg[x],F=realize(trans,Array(d).fill(D));
    check(F!==null,{k,m,x,d,D});
    for(let j=d;j<m;++j){
      let used=0;
      for(let a=0;a<m&&used<D;++a) if(a!==j){F.add(trans.edge(1<<j,a)); ++used;}
      check(used===D,{k,m,j,D});
    }
    for(const e of F){const y=Math.floor(e/m),i=e%m;E.add(host.edge(x+(y<<k),k+i));}
  }
  for(const face of host.faces)check(!face.every(e=>E.has(e)),{k,m,D,face});
  let controlled=0;
  for(let x=0;x<host.N;++x){
    const transverse=x>>k;if(transverse&&(transverse&(transverse-1)))continue;
    let deg=0;for(let i=0;i<k+m;++i)deg+=+E.has(host.edge(x,i));
    check(deg===D,{k,m,x,D,deg});++controlled;
  }
  return [host.faces.length,controlled];
}
report.coreTubes=[];
for(let k=0;k<=3;++k){
  const Q=cube(k);
  for(let m=2;m<=(k===3?4:6);++m){
    let tested=0,faces=0,controlled=0;
    for(let mask=0;mask<2**Q.edges.length;++mask){
      const E=new Set(Q.edges.filter((_,i)=>(mask>>i)&1));
      if(Q.faces.some(face=>face.every(e=>E.has(e))))continue;
      const v=verifyTube(k,m,E);if(v!==null){++tested;faces+=v[0];controlled+=v[1];}
    }
    report.coreTubes.push({core:k,transverse:m,degree:Math.floor((2*m+1)/3),tested,faces,controlled});
  }
}
console.log(JSON.stringify(report,null,2));
