'use strict';
const assert = require('node:assert/strict');
const counts = {productComparisons:0, thresholdTrials:0, sharedAcceptanceCases:0,
                hostEdges:0, rootedSquares:0, safeSquares:0, differenceTests:0};
function tuples(d,n) {
  if (!d) return [[]];
  return tuples(d-1,n).flatMap(t => Array.from({length:n},(_,j)=>[...t,j]));
}
function gap(x,p) { const t=(x%p+p)%p; return Math.min(t,p-t); }
function phi(x,p,R) { return Math.max(R-gap(x,p),0); }
function product(a) { return a.reduce((p,x)=>p*x,1); }
function image(z,c,p,R) { return product(z.map((x,i)=>phi(x-c[i],p,R))); }
function hellinger() {
  for(const [p,R,L] of [[7,2,1],[11,3,2],[17,4,3]]) {
    const points=tuples(L,p), x=Array(L).fill(0);
    const a=points.map(z=>image(z,x,p,R));
    const z=a.reduce((s,t)=>s+t*t,0);
    const oneMass=Array.from({length:p},(_,i)=>phi(i,p,R)**2).reduce((s,t)=>s+t);
    assert.equal(z,oneMass**L);
    for(const offset of tuples(L,5)) {
      const delta=offset.map(i=>i-2), b=points.map(v=>image(v,delta,p,R));
      const diff=b.reduce((s,v,i)=>s+Math.abs(v*v-a[i]*a[i]),0);
      const affinity=b.reduce((s,v,i)=>s+v*a[i],0);
      assert.ok(diff*diff<=4*(z*z-affinity*affinity));
      const factors=delta.map(h=>Array.from({length:p},(_,i)=>phi(i,p,R)*phi(i-h,p,R)).reduce((s,t)=>s+t));
      assert.equal(affinity,product(factors));
      assert.ok(z-affinity<=oneMass**(L-1)*factors.reduce((s,v)=>s+oneMass-v,0));
      counts.productComparisons++;
    }
  }
}
function trials() {
  const p=5,R=2,L=1,x=[0];
  const prototypes=tuples(L,p).flatMap(c=>Array.from({length:R**(2*L)},(_,u)=>[c,u+1]));
  function accepts(z,t) { return t[1]<=image(z,t[0],p,R)**2; }
  for(const y of tuples(L,p)) {
    const T=prototypes.length;
    let once=0, neither=0, both=0;
    for(const t of prototypes) {
      const a=accepts(x,t), b=accepts(y,t);
      once+=+(a!==b); neither+=+(!a&&!b); both+=+(a&&b);
      counts.thresholdTrials++;
    }
    const exact=tuples(2,T).filter(([i,j])=>{
      function color(z) { return accepts(z,prototypes[i])?0:accepts(z,prototypes[j])?1:2+z[0]; }
      return color(x)!==color(y);
    }).length;
    assert.equal(once+neither+both,T);
    assert.equal(exact,once*(T+neither)+(x[0]!==y[0]?neither*neither:0));
    assert.ok(exact*(T-neither)<=T*T*once+neither*neither*(T-neither));
    counts.sharedAcceptanceCases+=T*T;
  }
}
function graphTest() {
  const n=6,N=1<<n,p=7,R=3,L=2, dirs=Array.from({length:n},(_,i)=>i);
  const columns=[[1,2],[2,2],[2,1],[1,1],[2,1],[1,2]];
  const loc=Array.from({length:N},(_,x)=>[0,1].map(b=>dirs.reduce((u,i)=>u+((x>>i)&1)*columns[i][b],0)%p));
  let rand=95681;
  function sample(m){ rand=(Math.imul(rand,1664525)+1013904223)>>>0; return Math.floor(rand/4294967296*m); }
  const prototype=()=>[[sample(p),sample(p)],1+sample(R**(2*L))];
  const original=[[[2,2],1],...Array.from({length:19},prototype)];
  function colors(P) { return loc.map(v=>{const k=P.findIndex(([c,u])=>u<=image(v,c,p,R)**2); return k<0?P.length+v[0]+p*v[1]:k;}); }
  const C=colors(original);
  assert.ok(new Set(C).size>3);
  const perm=Array.from({length:20+p*p},()=>{const a=[...dirs]; for(let i=n-1;i>0;i--){const j=sample(i+1); [a[i],a[j]]=[a[j],a[i]];}return a;});
  const translate=perm.map(()=>sample(N));
  function seed(x,i) { let s=0; for(let j=0;j<i;j++)s^=x>>j&1;return !s; }
  function pulled(x,i,c) { let z=translate[c]; for(const j of dirs)z^=((x>>j)&1)<<perm[c][j];return seed(z,perm[c][i]); }
  function retained(x,i) {return C[x]===C[x^(1<<i)]&&pulled(x,i,C[x]);}
  for(let x=0;x<N;x++)for(const i of dirs){
    assert.equal(retained(x,i),retained(x^(1<<i),i));counts.hostEdges++;
    for(const j of dirs.slice(i+1)){
      const y=x^(1<<i),z=x^(1<<j),v=[x,y,z,y^(1<<j)];
      const safe=v.every(t=>C[t]===C[x]);
      const e=[[x,i],[x,j],[y,j],[z,i]];
      const bits=e.map(([u,k])=>retained(u,k));
      assert.ok(bits.some(t=>!t));
      if(safe){assert.deepEqual(bits,e.map(([u,k])=>pulled(u,k,C[x])));counts.safeSquares++;}
      counts.rootedSquares++;
    }
  }
  for(let t=0;t<original.length;t++){
    const Q=original.slice(),rep=prototype(); Q[t]=rep;const D=colors(Q);
    for(let x=0;x<N;x++)for(const i of dirs)for(const j of dirs.slice(i+1)){
      const v=[x,x^(1<<i),x^(1<<j),x^(1<<i)^(1<<j)];
      const safe=v.every(y=>C[y]===C[x]), changed=v.every(y=>D[y]===D[x])!==safe;
      if(changed) assert.ok(v.some(y=>[original[t],rep].some(([c])=>image(loc[y],c,p,R)>0)));
      counts.differenceTests++;
    }
  }
  assert.ok(counts.safeSquares>0);
}
hellinger(); trials(); graphTest();
console.log(JSON.stringify(counts,null,2));
