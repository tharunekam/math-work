'use strict';

// node check_death_cutoff_witness.js  (no external dependencies)
const b = 40;
const fac = [1n];
for (let j = 1; j <= b; ++j) fac.push(fac[j - 1] * BigInt(j));
const abs = x => x < 0n ? -x : x;
const norm1 = ([x, y]) => abs(x) + abs(y);
const pow = (a, j) => a ** BigInt(j);

// C[j] = 5^40 * 40! * sum_{h=0}^j ((136+72i)/5)^h/h!
const C = [];
let x = 1n, y = 0n, sx = 0n, sy = 0n;
for (let j = 0; j <= b; ++j) {
  const scale = pow(5n, b-j) * (fac[b] / fac[j]);
  sx += scale*x;
  sy += scale*y;
  C.push([sx, sy]);
  [x, y] = [136n*x-72n*y, 72n*x+136n*y];
}

// Compare Taylor terms around the rational center on radius 1/10.
// All terms have the additional common positive scale 10^b * b!.
const scale0 = pow(10n, b)*fac[b];
const constant = scale0 * norm1(C[b]);
const linear = pow(10n,b-1)*fac[b]*abs(C[b-1][0]);
let tail = 0n;
for (let j = 2; j <= b; ++j) {
  tail += pow(10n,b-j)*(fac[b]/fac[j])*norm1(C[b-j]);
}
if (100n*(constant+tail) >= 56n*linear || linear === 0n)
  throw Error('Taylor domination failed');
// |2-54/z|<1 is equivalent to |z-36|<18.
// Check |center-36|<179/10 so the whole radius-1/10 disk is admissible.
if (4n*(44n**2n+72n**2n) >= 179n**2n) throw Error('disk inclusion failed');
const ratio = ((constant+tail)*1000000n)/linear;
if (typeof console !== 'undefined') console.log('degree 40; Taylor ratio floor in millionths = '+ratio+'; one simple zero; entire disk physical');
