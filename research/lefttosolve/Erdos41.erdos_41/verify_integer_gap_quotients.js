"use strict";
function assert(ok,cause) { if (!ok) throw Error(cause); }
function ruler(size) {
  const sites=[0], gaps=new Set();
  while (sites.length < size) {
    let next=sites[sites.length-1]+1;
    while (sites.some(x => gaps.has(next-x))) next++;
    for (const x of sites) gaps.add(next-x);
    sites.push(next);
  }
  return sites;
}
function check(radix,r,depth) {
  const b=BigInt(radix), marks=ruler(4*r), seeds=[];
  for (let j=0; j<r; ++j) {
    const p=marks.slice(4*j,4*j+4);
    seeds.push(p.reduce((s,x) => s+b**BigInt(x-p[0]), 0n));
  }
  const A=[];
  for (const seed of seeds) {
    let x=seed;
    for (let i=0; i<depth; ++i,x*=b) A.push(x);
  }
  A.sort((x,y) => x<y ? -1 : x>y ? 1 : 0);
  const D=new Set(), T=new Set(), seedSet=new Set(seeds), gaps=[];
  for (let j=0; j<A.length; ++j) {
    for (let i=0; i<=j; ++i) {
      if (i<j) {
        const d=A[j]-A[i];
        assert(!D.has(d), "not Sidon");
        D.add(d); gaps.push([i,j,d]);
      }
      for (let k=0; k<=i; ++k) {
        const t=A[j]+A[i]+A[k];
        assert(!T.has(t), "not B3");
        T.add(t);
      }
    }
  }
  const fibers=Array.from({length:radix},()=>[]);
  for (const x of A) fibers[Number(x%b)].push(x/b);
  let defects=0, fiberDefects=0;
  for (const [i,j,d] of gaps) {
    if (d%b || D.has(d/b)) continue;
    assert(seedSet.has(A[i]) && seedSet.has(A[j]), "nonseed quotient defect");
    defects++;
  }
  for (const F of fibers) {
    for (let j=0; j<F.length; ++j) for (let i=0; i<j; ++i) {
      if (!D.has(F[j]-F[i])) fiberDefects++;
    }
  }
  assert(defects===fiberDefects, "fiber discrepancy identity failed");
  return [T.size,D.size,defects];
}
let rows=0, triples=0, gaps=0, defects=0;
for (const b of [4,5,7,10,11]) for (let r=1;r<=6;++r) for (const k of [4,7,10]) {
  const [t,d,f]=check(b,r,k); rows++; triples+=t; gaps+=d; defects+=f;
}
console.log(JSON.stringify({rows,triples,gaps,defects}));
