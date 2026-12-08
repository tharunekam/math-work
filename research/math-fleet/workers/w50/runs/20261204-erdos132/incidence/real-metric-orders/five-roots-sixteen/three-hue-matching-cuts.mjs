import assert from 'node:assert/strict';
import {count,neighbors} from './clebsch-digits.mjs';

function matchingCut(vertices,adjacent) {
  const fixed=vertices&-vertices;
  for (let part=(vertices-1)&vertices; part; part=(part-1)&vertices) {
    if (!(part&fixed)) continue;
    const rest=vertices^part;
    let matching=true;
    for (let q=vertices; q; q&=q-1) {
      const i=31-Math.clz32(q&-q);
      if (count[adjacent[i]&((part>>i)&1 ? rest : part)]>1) {
        matching=false;
        break;
      }
    }
    if (matching) return part;
  }
  return 0;
}

function failures(adjacent) {
  const histogram={};
  for (let vertices=1; vertices<65536; ++vertices) {
    if (count[vertices]<8) continue;
    if (matchingCut(vertices,adjacent)) {
      const t=count[vertices];
      histogram[t]=(histogram[t]??0)+1;
    }
  }
  return histogram;
}

const two=failures(neighbors[0].map((mask,i)=>mask|neighbors[1][i]));
const one=failures(neighbors[0]);
assert.deepEqual(two,{8:20});
assert.deepEqual(one,{8:11430,9:6720,10:3096,11:816,12:80});
console.log(JSON.stringify({two,one}));
