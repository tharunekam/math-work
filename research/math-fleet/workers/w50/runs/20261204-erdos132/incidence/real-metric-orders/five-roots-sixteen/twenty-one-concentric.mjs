import assert from 'node:assert/strict';
import {count,cosets,neighbors,edges} from './clebsch-digits.mjs';

const histograms=new Map();
let admissible=0;
for (let C=1; C<65536; ++C) {
  const t=21-count[C];
  if (t<0 || t>count[C]) continue;
  for (let T=C; ; T=(T-1)&C) {
    if (count[T]===t && edges.every(e=>2*e[C]+2*e[T]-e[C^T]>=66)) {
      ++admissible;
      const peaks=neighbors.map(ns=>{
        let peak=0;
        for (let q=T; q; q&=q-1) {
          const i=31-Math.clz32(q&-q);
          peak=Math.max(peak,count[C&ns[i]]);
        }
        return peak;
      }).sort();
      assert.ok(peaks[0]>=4);
      const key=peaks.join('');
      histograms.set(key,(histograms.get(key)??0)+1);
    }
    if (!T) break;
  }
}
assert.equal(admissible,410400);
const H=cosets[0].reduce((mask,x)=>mask|(1<<x),0);
const internal=edges.map(e=>e[H]).sort((a,b)=>a-b);
assert.deepEqual(internal,[0,5,5]);
console.log(JSON.stringify({admissible,histograms:Object.fromEntries(histograms),internal},null,2));
