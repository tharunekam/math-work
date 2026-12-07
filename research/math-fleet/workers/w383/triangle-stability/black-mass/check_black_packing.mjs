// Node.js 20+. Checks only the finite instances specified here.
import assert from "node:assert/strict";

function build(seed, length) {
  const rows = new Array(length);
  rows[0] = BigInt(seed);
  for (let t = 1; t < length; t++) {
    const old = rows[t - 1];
    rows[t] = (old << 2n) ^ ((old << 1n) | old);
  }
  return (t, z) => t >= 0 && t < length && t + z >= 0 &&
    Boolean((rows[t] >> BigInt(t + z)) & 1n);
}
function distance([t,z],[u,w]) { return Math.max(Math.abs(t-u),Math.abs(z-w)); }
function branches(bit,t,z,r) {
  const out = [[t,z]];
  for (let i = -r; i <= r; i++) {
    if (bit(t-r,z+i)) {out.push([t-r,z+i]); break;}
  }
  for (const dir of [-1,1]) {
    let found;
    for (let s = 0; s <= r && !found; s++) {
      for (const v of [r, r+1]) {
        if (bit(t+s,z+dir*v)) {found=[t+s,z+dir*v]; break;}
      }
    }
    if (found) out.push(found);
  }
  assert.equal(out.length,4);
  for (let i=0; i<4; i++) {
    assert(bit(...out[i]) && distance(out[0],out[i]) <= r+1);
    for (let j=0; j<i; j++) assert(distance(out[i],out[j]) >= r);
  }
  return out;
}
let lightChecks=0;
for (let seed=1; seed<256; seed++) {
  const bit=build(seed,31);
  for (let t=5; t<=20; t++) for (let z=-t; z<t+8; z++) {
    if (bit(t,z)) for (const r of [1,2,3,4,5]) {
      branches(bit,t,z,r);
      lightChecks++;
    }
  }
}
const radius=n=>3**n-1;
const scaleChecks=[];
for (let n=0; n<=5; n++) {
  const root=[radius(n),-radius(n)];
  const bit=build(1,2*radius(n)+1);
  const leaves=[];
  function descend(t,z,h) {
    if (!h) {leaves.push([t,z]);return;}
    const r=2*radius(h-1)+1;
    for (const [u,w] of branches(bit,t,z,r)) descend(u,w,h-1);
  }
  descend(...root,n);
  assert(leaves.every(p=>bit(...p)&&distance(p,root)<=radius(n)));
  assert.equal(new Set(leaves.map(p=>p.join(","))).size,4**n);
  scaleChecks.push({depth:n,radius:radius(n),distinctOccupancies:leaves.length});
}
console.log(JSON.stringify({localBoundaryTests:lightChecks,multiscale:scaleChecks},null,2));
