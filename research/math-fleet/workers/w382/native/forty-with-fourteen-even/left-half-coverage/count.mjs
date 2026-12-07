/** Count the physical 45-site prefixes covered by the fourteen-even-site theorem. */
import {readFileSync} from "node:fs";
import assert from "node:assert/strict";

const input = JSON.parse(readFileSync(new URL("../census.json",import.meta.url),"utf8"));
const weights = Array.from({length:10},(_,j)=>j+14);
const total = Array(10).fill(0);

/** Fixing the 23 even sites turns each surviving progression into an edge among odd sites. */
function reducedCounts(key) {
  const rules = Array.from({length:22},()=>new Set());
  for (let start=0;start<45;start++) {
    for (let step=1;start+3*step<45;step++) {
      let residual=0, impossible=false;
      for (let term=0;term<4;term++) {
        const j=start+term*step;
        if (j%2) residual |= 1<<(j>>1);
        else if (!(key&(1<<(j>>1)))) impossible=true;
      }
      if (impossible) continue;
      assert.ok(residual);
      const last=31-Math.clz32(residual);
      rules[last].add(residual^(1<<last));
    }
  }
  const counts=Array(23).fill(0);
  function extend(start,selected,extra) {
    counts[extra]++;
    for (let j=start;j<22;j++) {
      let legal=true;
      for (const edge of rules[j]) {
        if ((selected&edge)===edge) { legal=false; break; }
      }
      if (legal) extend(j+1,selected|(1<<j),extra+1);
    }
  }
  extend(0,0,0);
  return counts;
}

/** Direct comparison using only the ordinary 45-site definition of a four-term progression. */
function physicalCounts(key) {
  let original=0n;
  for (let j=0;j<23;j++) {
    if (key&(1<<j)) original |= 1n<<BigInt(2*j);
  }
  const counts=Array(23).fill(0);
  function extend(start,selected,extra) {
    counts[extra]++;
    for (let j=start;j<45;j+=2) {
      const board=selected|(1n<<BigInt(j));
      let legal=true;
      for (let d=1n;3n*d<45n;d++) {
        if (board&(board>>d)&(board>>(2n*d))&(board>>(3n*d))) { legal=false; break; }
      }
      if (legal) extend(j+2,board,extra+1);
    }
  }
  extend(1,original,0);
  return counts;
}

console.log(["even_prefix",...weights].join("\t"));
for (const key of input.initial_masks) {
  assert.equal(key.toString(2).replace(/0/g,"").length,14);
  const a=reducedCounts(key),b=physicalCounts(key);
  assert.deepEqual(a,b);
  assert.ok(a.slice(10).every(n=>n===0));
  console.log([key,...a.slice(0,10)].join("\t"));
  a.slice(0,10).forEach((n,j)=>total[j]+=n);
}
console.log(["total",...total].join("\t"));
