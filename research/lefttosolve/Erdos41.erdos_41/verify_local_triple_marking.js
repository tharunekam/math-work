'use strict';
const assert = (ok, msg) => { if (!ok) throw Error(msg); };
const totals = { sets: 0, lags: 0, sharedPairs: 0, markedWindows: 0, markedAssignments: 0 };
function triples(a) {
  const out = new Map();
  for (const x of a) for (const y of a) if (x <= y)
    for (const z of a) if (y <= z) {
      const s = x + y + z;
      if (out.has(s)) return null;
      out.set(s, [x,y,z]);
    }
  return out;
}
function check(a, reps) {
  const n = a.length, quad = new Map(), shared = new Map();
  for (const x of a) for (const y of a) for (const z of a) for (const w of a) {
    const h = x+y-z-w;
    if (h) quad.set(h, (quad.get(h)||0)+1);
  }
  for (const [x,u] of reps) for (const [y,v] of reps)
    if (x!==y && u.some(k=>v.includes(k))) {
      shared.set(x-y,(shared.get(x-y)||0)+1);
      ++totals.sharedPairs;
    }
  for (const [h,k] of quad) {
    assert(k <= 4*n, 'quad bound at '+h);
    ++totals.lags;
  }
  for (const [h,k] of shared) assert(k<=4*n*n,'sharing bound at '+h);
  ++totals.sets;
}
function markCheck(a) {
  const B = a.filter((_,i)=>i%3!==2), C = a.filter((_,i)=>i%3===2);
  const supports = [];
  for (const b of B) for (const v of B) if (b<v) for (const c of C)
    supports.push([b,v,c].map(x=>a.indexOf(x)));
  for (let i=0;i<supports.length;++i) for(let j=i+1;j<supports.length;++j){
    const u=supports[i],v=supports[j];
    if(u.some(x=>v.includes(x))) continue;
    const counts=[0,0,0,0];
    for(let s=0;s<2**a.length;++s){
      const keep=xs=>Number(xs.every(k=>(s>>k)&1));
      ++counts[keep(u)+2*keep(v)];
    }
    const unit=2**(a.length-6);
    assert(counts.every((x,j)=>x===unit*[49,7,7,1][j]),'joint thinning');
    ++totals.markedWindows;
    totals.markedAssignments+=2**a.length;
  }
}
function extend(a, max) {
  const reps=triples(a);
  if (!reps) return;
  check(a,reps);
  for(let z=a[a.length-1]+1;z<=max;++z) extend([...a,z],max);
}
extend([0],24);
const greedy=[0];
for(let x=1;greedy.length<9;++x) if(triples([...greedy,x])) greedy.push(x);
check(greedy,triples(greedy));
markCheck(greedy);
assert(totals.markedWindows>0,'missing disjoint support');
console.log(JSON.stringify(totals));
