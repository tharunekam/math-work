import assert from 'node:assert/strict';
import {count, cosets, neighbors, edges, multiply, power, projection} from './clebsch-digits.mjs';

function image(C,T,a,offset,frob) {
  let occupied=0, doubled=0;
  for (let i=0; i<16; ++i) {
    const j=multiply(a,power(i,frob))^offset;
    if ((C>>i)&1) occupied |= 1<<j;
    if ((T>>i)&1) doubled |= 1<<j;
  }
  return 65536*occupied+doubled;
}

function requiredHues(C,T,neigh) {
  let minimum=1;
  for (let q=T; q; q&=q-1) {
    const i=31-Math.clz32(q&(-q));
    const sites=count[neigh[i]&C]+count[neigh[i]&T];
    const doubles=count[neigh[i]&T];
    if (count[neigh[i]&C]>3 || doubles>2 || sites>8) return 3;
    if (count[neigh[i]&C]>1 || doubles>1 || sites>2) minimum=2;
  }
  return minimum;
}

const subfieldUnits=[1,6,7];
for (const u of cosets[0]) for (const orbit of cosets) {
  const values=orbit.map(d=>projection(d,u));
  assert.equal(values.filter(x=>x===0).length,1);
  assert.deepEqual(subfieldUnits.map(x=>values.filter(y=>y===x).length).sort(),[0,2,2]);
}

const siteCount=Number(process.argv[2] ?? 19);
const tileSites=Number(process.argv[3] ?? siteCount);
const endpoints={
  '19,19': {minTwins:6, counts:[587760,960,960], orbits:[[2047,255,480],[7423,255,240],[8159,3851,240]]},
  '20,19': {minTwins:9, counts:[0,0,0], orbits:[]},
  '20,20': {minTwins:3, counts:[2128908,180,180], orbits:[[4095,255,120],[15615,15555,60]]}
};
const endpoint=endpoints[[siteCount,tileSites].join(',')];
assert.ok(endpoint, 'expected a documented population and tile size');
let enoughMass=0, observers=0;
const seen=new Set(), reps=[];
for (let C=1; C<65536; ++C) {
  const t=tileSites-count[C];
  if (t<endpoint.minTwins || t>count[C]) continue;
  for (let T=C; ; T=(T-1)&C) {
    if (count[T]===t) {
      const cap=edges.map(E=>Math.floor((2*E[C]+2*E[T]-E[C^T])/(siteCount+1)));
      if (cap.reduce((a,b)=>a+b,0)>=7) {
        ++enoughMass;
        const lower=neighbors.map(ns=>requiredHues(C,T,ns));
        if (lower.every((k,h)=>k<=cap[h])) {
          ++observers;
          if (!seen.has(65536*C+T)) {
            const old=seen.size;
            for (let a=1;a<16;++a) for (let k=0;k<16;++k)
              for (const f of [1,2,4,8]) seen.add(image(C,T,a,k,f));
            reps.push({C,T,cap,lower,orbitSize:seen.size-old});
          }
        }
      }
    }
    if (!T) break;
  }
}

function orientations(C,T,bank,value) {
  const sites=Array.from({length:16},(_,i)=>i).filter(i=>(T>>i)&1);
  const choices=sites.map(i=>cosets[0].filter(u=>cosets[bank].every(d=>{
    if (!((C>>(i^d))&1)) return true;
    const p=projection(d,u);
    return p===0 || p===value;
  })));
  const chosen=[];
  function visit(k) {
    if (k===sites.length) return 1;
    let leaves=0;
    for (const u of choices[k]) {
      const allowed=chosen.every((v,j)=>{
        const delta=sites[k]^sites[j], a=projection(delta,u), b=projection(delta,v);
        return a===0 || b===0 || a===b;
      });
      if (allowed) {
        chosen.push(u);
        leaves+=visit(k+1);
        chosen.pop();
      }
    }
    return leaves;
  }
  return visit(0);
}
for (const r of reps) {
  assert.deepEqual(r.lower,r.cap);
  assert.deepEqual(r.cap.slice().sort(),[2,3,3]);
  r.largestTwoHueNeighborhood=Math.max(...Array.from({length:16},(_,i)=>
    (r.T>>i)&1 ? count[r.C & neighbors[r.cap.indexOf(2)][i]] : 0));
  assert.equal(r.largestTwoHueNeighborhood,3);
  r.assignments=subfieldUnits.map(v=>orientations(r.C,r.T,r.cap.indexOf(2),v));
  assert.deepEqual(r.assignments,[0,0,0]);
}
assert.deepEqual([enoughMass,observers,seen.size],endpoint.counts);
assert.deepEqual(reps.map(r=>[r.C,r.T,r.orbitSize]),endpoint.orbits);
console.log(JSON.stringify({enoughMass,observers,reps},null,2));
