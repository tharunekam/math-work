import assert from 'node:assert/strict';
import {cosets,count,neighbors,edges} from './clebsch-digits.mjs';

const histogram={};
for (let T=1; T<65536; ++T) {
  let good=true;
  for (let q=T; q; q&=q-1) {
    const i=31-Math.clz32(q&-q);
    if (count[T&neighbors[0][i]]>2) {good=false; break;}
  }
  if (good) histogram[count[T]]=(histogram[count[T]]??0)+1;
}
assert.deepEqual(histogram,{1:16,2:120,3:560,4:1660,5:2688,6:2152,7:720,8:90});
const H=cosets[0].reduce((m,i)=>m|(1<<i),0);
for (const i of cosets[0]) assert.deepEqual(neighbors.map(n=>count[n[i]&H]).sort(),[0,2,2]);
console.log(JSON.stringify({histogram}));
