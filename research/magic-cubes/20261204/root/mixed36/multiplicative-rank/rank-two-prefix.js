"use strict";

const assert = require("node:assert/strict");
const rects = [];
const adj = [];
for (let i = 0; i < 3; i++) for (let j = i+1; j < 3; j++) {
  for (let k = 0; k < 3; k++) for (let l = k+1; l < 3; l++) {
    rects.push([3*i+k,3*i+l,3*j+k,3*j+l]);
  }
}
for (let i = 0; i < 9; i++) {
  if (i%3 < 2) adj.push([i,i+1]);
  if (i < 6) adj.push([i,i+3]);
}
let flags = [[]];
const prefixCounts = [];
for (let cell = 0; cell < 9; cell++) {
  const partial = [];
  const fresh = rects.filter(ix => ix[3] === cell);
  function add(next) {
    if (!fresh.every(ix => {
      const levels = ix.map(i => next[i]);
      const minimum = Math.min(...levels);
      return levels.filter(x => x === minimum).length >= 2;
    })) return;
    partial.push(next);
  }
  for (const v of flags) {
    const sz = v.length ? Math.max(...v)+1 : 0;
    for (let x = 0; x < sz; x++) add([...v,x]);
    for (let x = 0; x <= sz; x++) add([...v.map(y => y < x ? y : y+1),x]);
  }
  flags = partial;
  prefixCounts.push(flags.length);
}
assert.deepEqual(prefixCounts,[1,3,13,75,137,225,1675,2897,4207]);
const size = Math.ceil(flags.length/32);
const all = new Uint32Array(size);
const mask = Array.from({length:9},() => Array.from({length:9},() => new Uint32Array(size)));
flags.forEach((f,k) => {
  const word=k>>>5, bit=1<<(k%32);
  all[word] |= bit;
  for(let i=0;i<9;i++) for(let j=0;j<9;j++) if(f[i]>f[j]) mask[i][j][word] |= bit;
});
function requireGreater(set,i,j) {
  const bits=mask[i][j];
  for(let w=0;w<size;w++) set[w] &= bits[w];
}
function count(set) {
  let n=0;
  for(let x of set) while(x){x=(x&(x-1))>>>0; n++;}
  return n;
}
let ordered=0, distinct=0, beforeLast=0, triangle=0, pointed=0;
for(const a of flags) for(const b of flags) {
  if(!adj.every(([i,j]) => a[i]<a[j] || b[i]<b[j])) continue;
  ordered++;
  if(new Set(a.map((v,i)=>8*v+b[i])).size !== 9) continue;
  distinct++;
  const negative=all.slice(), difference=all.slice();
  for(let i=0;i<9;i++) for(let j=0;j<9;j++) if(i!==j) {
    if(a[i]<=a[j] && b[i]<=b[j]) requireGreater(negative,i,j);
    if(a[i]>=a[j] && b[i]<=b[j]) requireGreater(difference,j,i);
  }
  beforeLast += count(negative);
  pointed += count(difference);
  for(const [i,j] of adj) if(b[i]<=b[j]) requireGreater(negative,i,j);
  triangle += count(negative);
}
const out={prefixCounts,ordered,distinct,beforeLast,triangle,pointed};
assert.deepEqual([ordered,distinct,beforeLast,triangle,pointed],[29524,2790,452,0,0]);
console.log(JSON.stringify(out,null,2));
