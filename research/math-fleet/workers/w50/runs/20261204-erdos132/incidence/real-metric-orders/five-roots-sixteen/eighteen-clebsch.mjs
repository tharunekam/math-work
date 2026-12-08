import assert from 'node:assert/strict';
import {count, cosets, neighbors, edges} from './clebsch-digits.mjs';

// At n=18 the large bank and spectral bound force 8 or 9 diameter doubles.
// C = occupied digit set, T = its doubled digits, U = its singles.
const counts = {tested:0, enoughMass:0, passesObserverBounds:0};
for (let C=1; C<65536; ++C) {
  const t=18-count[C];
  if (t!==8 && t!==9) continue;
  for (let T=C; ; T=(T-1)&C) {
    if (count[T]===t) {
      ++counts.tested;
      const U = C ^ T;
      const maxColors = edges.map(E => Math.floor((2*E[C]+2*E[T]-E[U])/19));
      if (maxColors.reduce((a,b)=>a+b,0)>=7) {
        ++counts.enoughMass;
        const minimum = neighbors.map(neigh => {
          let needed=1;
          for (let q=T; q!==0; q&=q-1) {
            const digit=31-Math.clz32(q&(-q));
            const doubles=count[neigh[digit]&T];
            const sites=doubles+count[neigh[digit]&C];
            if (doubles>2 || sites>8) return 3;
            if (doubles>1 || sites>2) needed=2;
          }
          return needed;
        });
        if (minimum.every((k,i)=>k<=maxColors[i])) ++counts.passesObserverBounds;
      }
    }
    if (!T) break;
  }
}
assert.deepEqual(counts,{tested:371800,enoughMass:2640,passesObserverBounds:0});
console.log(JSON.stringify({cosets,counts},null,2));
