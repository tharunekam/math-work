"use strict";

// Deterministic exact checks for unmarked pair-sum edit rigidity and graph coding.
function assert(ok, text) {
  if (!ok) throw new Error(text);
}
function pairs(row) {
  const set = new Set();
  for (let j = 0; j < row.length; ++j)
    for (let i = 0; i <= j; ++i) set.add(row[i] + row[j]);
  return set;
}
function triplesUnique(row) {
  const seen = new Set();
  for (let k = 0; k < row.length; ++k)
    for (let j = 0; j <= k; ++j)
      for (let i = 0; i <= j; ++i) {
        const s = row[i]+row[j]+row[k];
        if (seen.has(s)) return false;
        seen.add(s);
      }
  return true;
}
function differences(row) {
  const set = new Set();
  for (const x of row) for (const y of row) if (x>y) set.add(x-y);
  return set;
}
function disjoint(x, y) {
  for (const v of x) if (y.has(v)) return false;
  return true;
}
let state = 2613476049;
function rnd() {
  state ^= state << 13;
  state ^= state >>> 17;
  state ^= state << 5;
  return BigInt(state >>> 0);
}
function between(lo, hi) {
  return lo + ((hi-lo) * ((rnd()<<32n)+rnd()) >> 64n);
}
function graphAudit(name, edge, n) {
  let u = [], v = [], oldMax = 100n, checks = 0;
  for (let j=0; j<n; ++j) {
    let found = false;
    for (let attempt=0; attempt<200 && !found; ++attempt) {
      const q = oldMax * 10000n + rnd()%9973n;
      const nu = [...u,q];
      const nv = [...v,between(q/2n,3n*q/5n)];
      for (let i=0; i<=j; ++i) if (edge(i,j)) {
        const c = between(q/5n,2n*q/5n);
        nv.push(c, q + nu[i]-c);
      }
      ++checks;
      if (!triplesUnique(nu) || !triplesUnique(nv) ||
          !disjoint(new Set(nu),new Set(nv)) ||
          !disjoint(differences(nu),differences(nv))) continue;
      const sums = pairs(nv);
      let correct = true;
      for (let k=0; k<=j; ++k) for (let i=0; i<=k; ++i)
        if (sums.has(nu[i]+nu[k]) !== edge(i,k)) correct = false;
      if (!correct) continue;
      u=nu; v=nv; oldMax=[...u,...v].reduce((a,b)=>a>b?a:b);
      found=true;
    }
    assert(found, "could not realize "+name+" at "+j);
  }
  const sitePairs = u.length*(u.length+1)/2;
  const vTriples = v.length*(v.length+1)*(v.length+2)/6;
  return {name, a:u.length,b:v.length,sitePairs,vTriples,steps:checks};
}

function lost(x,y,H) {
  let n=0;
  for(const v of x) if(v<=H&&!y.has(v)) ++n;
  return n;
}
function finiteEdits() {
  // All subsets of a single base-8 row are B3; their shared pair labels are exactly
  // the unordered pairs in the common row. Track both sides at every shifted event.
  let big=1n;
  const universe=[];
  for(let i=0;i<25;++i){universe.push(big);big*=8n;}
  const specialA=[universe[0],universe[2],universe[4]];
  const specialB=[universe[1],universe[3]];
  const A=[...specialA,...universe.slice(5)], B=[...specialB,...universe.slice(5)];
  const S=pairs(A), T=pairs(B);
  assert(triplesUnique(A)&&triplesUnique(B),"finite-edit test lacks B3");
  let full=0,cuts=0,betweenMax=0;
  for(let i=5;i<25;++i) {
    const x=universe[i], a=A.filter(t=>t<=x).length,b=B.filter(t=>t<=x).length;
    const p=specialA.length,q=specialB.length,m=i-4;
    const expected=(p+q)*m+p*(p+1)/2+q*(q+1)/2;
    assert(lost(S,T,2n*x)+lost(T,S,2n*x)===expected,"full-cut quantization");
    ++full;
    for(const delta of [0n,...specialA,...specialB]) {
      const h=x+delta,e=lost(S,T,h)+lost(T,S,h), gap=Math.abs(e-(p+q)*Math.max(a,b));
      betweenMax=Math.max(betweenMax,gap);
      assert(gap<=16,"uniform between-cut error");
      ++cuts;
    }
  }
  return {fullCuts:full,partialCuts:cuts,maxAbsoluteError:betweenMax};
}
const result = {
  graphRealizations:[
    graphAudit("complete",(i,j)=>true,8),
    graphAudit("empty",(i,j)=>false,8),
    graphAudit("successors-and-last-loop",(i,j)=>j===i+1 || i===7&&j===7,8),
    graphAudit("irregular",(i,j)=>((17*i+19*j+3*i*j)%7)<3,9)
  ],
  edits:finiteEdits()
};
console.log(JSON.stringify(result,null,2));
