#!/usr/bin/env node
"use strict";
const assert = require("node:assert/strict");
const n = 133;

// At a fixed multiplier u, the permitted point triples are the u-orbits.
// The antipodal choice in each of 22 unsigned difference classes determines
// f(d), the third point on {0,d}. Its two values are -u*d and -u^2*d.
function verifyMultiplier(u) {
  assert.equal((u*u+u+1)%n,0);
  const first = new Uint8Array(n), second = new Uint8Array(n);
  const group = new Int8Array(n).fill(-1);
  const representatives=[];
  for (let d=1; d<n; d++) {
    if (group[d]!==-1) continue;
    const index=representatives.length;
    representatives.push(d);
    let v=d;
    for (let j=0; j<3; j++, v=v*u%n) {
      for (const [w,positive] of [[v,true],[n-v,false]]) {
        assert.equal(group[w],-1);
        group[w]=index;
        const a=n-u*w%n, b=n-u*u*w%n;
        first[w]=positive ? a : b;
        second[w]=positive ? b : a;
      }
    }
  }
  assert.equal(representatives.length,22);

  // Left translation at 0 acts by f. At b it acts by b+f(x-b).
  // Every product orbit in a full geometry has length exactly 2, 3 or 5.
  function validPair(f,b) {
    for (let start=0; start<n; start++) {
      let y=start, closed=false;
      for (let k=1; k<=5; k++) {
        const z=f[y]-b;
        y=f[z<0 ? z+n : z]+b;
        if (y>=n) y-=n;
        if (y===start) {
          if (k!==2 && k!==3 && k!==5) return false;
          closed=true;
          break;
        }
      }
      if (!closed) return false;
    }
    return true;
  }

  const tables=2**22, f=new Uint8Array(n);
  let passOne=0, passBoth=0;
  for (let mask=0; mask<tables; mask++) {
    for (let d=1; d<n; d++)
      f[d]=(mask>>>group[d]&1) ? second[d] : first[d];
    if (!validPair(f,1)) continue;
    passOne++;
    if (validPair(f,2)) passBoth++;
  }
  return {u,classes:representatives.length,tables,passOne,passBoth};
}

const results=[verifyMultiplier(11),verifyMultiplier(30)];
assert.deepEqual(results.map(r=>[r.passOne,r.passBoth]),[[848,0],[916,0]]);
console.log(JSON.stringify(results,null,2));
