"use strict";
// node verify_weak_prefix_extraction.js [universe-size, default 18]
function insist(ok, message) { if (!ok) throw Error(message); }
function append(map, key, val) {
  const v = map.get(key);
  if (v === undefined) map.set(key, [val]); else v.push(val);
}
function pairs(A) {
  const sums = new Map(), gaps = new Map();
  for (let j = 0; j < A.length; ++j) for (let i = 0; i < j; ++i) {
    const a = A[i], b = A[j];
    append(sums, a + b, [a,b]);
    append(gaps, b - a, [a,b]);
  }
  return {sums,gaps};
}
function sidon(A) {
  const vals = new Set();
  for (let j = 0; j < A.length; ++j) for (let i = 0; i <= j; ++i) {
    const s = A[i]+A[j];
    if (vals.has(s)) return false;
    vals.add(s);
  }
  return true;
}
function proper(A, weak) {
  const vals = new Map();
  for (let k = 0; k < A.length; ++k) for (let j = 0; j < k; ++j) for (let i = 0; i < j; ++i) {
    const s = A[i]+A[j]+A[k], old = vals.get(s);
    if (old && !weak) return false;
    if (old && old.some(([x,y,z]) => [x,y,z].every(t => t!==i && t!==j && t!==k))) return false;
    append(vals,s,[i,j,k]);
  }
  return true;
}
function signedStats(A) {
  const signed = new Map();
  for (const b of A) for (let j = 0; j < A.length; ++j) for (let i = 0; i < j; ++i) {
    if (A[i]!==b && A[j]!==b) append(signed,b-A[i]-A[j],[b,A[i],A[j]]);
  }
  let peak=0, collisions=0, excess=0;
  for(const fibre of signed.values()) {
    peak = Math.max(peak,fibre.length);
    collisions += fibre.length*(fibre.length-1)/2;
    excess += fibre.length-1;
  }
  insist(peak<=3 && excess<=collisions && 2*collisions<=7*A.length*(A.length-1),"signed fibre");
  return {peak,collisions,excess};
}
function extract(A) {
  const {sums,gaps} = pairs(A), mate=new Map(), removed=new Set();
  function kill([a,b]) {
    insist((!mate.has(a)||mate.get(a)===b)&&(!mate.has(b)||mate.get(b)===a),"overlapping arms");
    mate.set(a,b); mate.set(b,a); removed.add(b);
  }
  for (const group of sums.values()) if (group.length>=5) group.forEach(kill);
  for (const group of gaps.values()) if (group.length>=16) group.forEach(kill);
  const C=[];
  for(let i=0;i<A.length;++i) {
    if(!removed.has(A[i]) && sidon([...C,A[i]])) C.push(A[i]);
    insist(134*C.length>=3*(i+1),"prefix");
  }
  insist(sidon(C)&&proper(C,false),"extracted restricted Sidon");
  return {size:A.length, retained:C.length, ...signedStats(C)};
}
function run(universe) {
  insist(Number.isSafeInteger(universe)&&universe>=0 && universe<=30,"universe");
  let nodes=0, maxSize=0, maxPeak=0, maxCollisions=0;
  function visit(A,next) {
    ++nodes;
    const o=extract(A);
    maxSize=Math.max(maxSize,A.length);maxPeak=Math.max(maxPeak,o.peak);
    maxCollisions=Math.max(maxCollisions,o.collisions);
    for(let t=next;t<universe;++t) {
      const B=[...A,t]; if(proper(B,true)) visit(B,t+1);
    }
  }
  visit([],0);
  const sharp=[0,1,4,10,15,17];
  insist(sidon(sharp)&&proper(sharp,false),"sharp row");
  const sharpStats=signedStats(sharp);
  insist(sharpStats.peak===3,"sharpness");
  const twins=[], bilateral=[], middle=10n**20n;
  for(let i=0;i<16;++i) {
    const base=10n**BigInt(i);
    twins.push(4n*base,4n*base+1n);
    bilateral.push(middle-base,middle+base);
  }
  bilateral.sort((a,b)=>a<b?-1:a>b?1:0);
  insist(proper(twins,true)&&proper(bilateral,true),"rich examples");
  return {universe,nodes,maxSize,maxPeak,maxCollisions,sharp,sharpStats,
    translated:extract(twins),symmetric:extract(bilateral)};
}
if(typeof module!=="undefined"&&require.main===module) console.log(JSON.stringify(run(Number(process.argv[2]||18))));
