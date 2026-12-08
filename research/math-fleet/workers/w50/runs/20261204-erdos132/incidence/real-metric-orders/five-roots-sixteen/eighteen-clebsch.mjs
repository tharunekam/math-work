import assert from 'node:assert/strict';

// Represent F16 as F2[X]/(X^4 + X + 1). The powers of X partition F16*.
const powers = [1];
for (let j = 1; j < 15; ++j) {
  let x = powers[j-1] << 1;
  if (x & 16) x ^= 19;
  powers.push(x);
}
assert.equal(new Set(powers).size, 15);
const cosets = [0,1,2].map(h => powers.filter((_,j) => j % 3 === h));
const count = new Uint8Array(65536);
for (let m=1; m<count.length; ++m) count[m]=count[m>>1]+(m&1);
const neighbors = cosets.map(H => Array.from({length:16}, (_,x) =>
  H.reduce((mask,h) => mask | (1 << (x ^ h)), 0)));
const edges = neighbors.map(neigh => {
  const result = new Uint8Array(65536);
  for (let m=1; m<result.length; ++m) {
    const rest=m & (m-1), i=31-Math.clz32(m ^ rest);
    result[m]=result[rest]+count[neigh[i]&rest];
  }
  return result;
});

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
