import assert from 'node:assert/strict';
import {count,neighbors,edges} from './clebsch-digits.mjs';

const bank=0;
let numerator=0,denominator=1,admissible=0,largest=0,largestCount=0;
for (let C=1; C<65536; ++C) {
  let eligible=C;
  for (let q=C; q; q&=q-1) {
    const i=31-Math.clz32(q&-q);
    if (count[C&neighbors[bank][i]]>3) eligible &= ~(1<<i);
  }
  for (let T=eligible; ; T=(T-1)&eligible) {
    const s=count[C]+count[T], e=edges[bank];
    const total=2*e[C]+2*e[T]-e[C^T];
    ++admissible;
    if (total*denominator>numerator*s) { numerator=total; denominator=s; }
    if (s>largest) {largest=s; largestCount=1;} else if (s===largest) ++largestCount;
    if (!T) break;
  }
}
assert.equal(numerator,3*denominator);
assert.deepEqual([largest,largestCount],[22,16]);
console.log(JSON.stringify({admissible,numerator,denominator,largest,largestCount}));
