// Exact counts on the closed interval [X,2X]. Node 18 or later.
// At X=1,000,000, width 1 gives 5,635 square incidences and zero nonsquare
// incidences. Width 8 gives 9,511 square and 14,439 nonsquare incidences.
// The disjoint consecutive-prime construction accounts for 4,343 inputs at width 8.
import assert from 'node:assert/strict';

const X = 1_000_000;
const upper = 2*X;
const least = new Uint32Array(upper+1);
for (let p = 3; p*p <= upper; p += 2) {
  if (!least[p]) {
    for (let r = p*p; r <= upper; r += 2*p) {
      if (!least[r]) least[r] = p;
    }
  }
}
const fib = [1,2];
while (fib.at(-1) <= upper) fib.push(fib.at(-1)+fib.at(-2));
const set = new Set();
for (const f of fib) {
  for (const g of fib) {
    if (g*g > upper-f) break;
    if (f%2 || g%2) set.add(f+g*g);
  }
}
const shifts = [...set].sort((a,b) => a-b);
function firstAtLeast(v) {
  let l = 0, r = shifts.length;
  while (l < r) {
    const i = Math.floor((l+r)/2);
    if (shifts[i] < v) l=i+1;
    else r=i;
  }
  return l;
}
for (const d of [1,2,4,8,16,32,64]) {
  const hits = new Uint8Array(X+1);
  const totals = [0,0]; // square, nonsquare
  for (let r = 9; r < upper; r+=2) {
    const p = least[r];
    if (!p) continue;
    const last = Math.min(upper, (p+d)**2)-r;
    const first = Math.max(2, X-r);
    if (last < first) continue;
    const square = p*p === r;
    const end = firstAtLeast(last+1);
    for (let i = firstAtLeast(first); i<end; i++) {
      hits[r+shifts[i]-X] |= square ? 1 : 2;
      totals[square ? 0 : 1]++;
    }
  }
  const types = [0,0,0,0];
  for (const t of hits) types[t]++;
  const consecutive = new Set();
  let prev = 0;
  for (let q = 3; q<=2*Math.sqrt(2*X); q+=2) {
    if (least[q]) continue;
    const p = prev;
    prev=q;
    if (!p || q-p+1>2*d) continue;
    for (const h of shifts) {
      if (h>p || p*q+h>upper) break;
      const n=p*q+h;
      if (n<X) continue;
      assert.ok((hits[n-X]&2) !== 0);
      assert.ok(!consecutive.has(n));
      consecutive.add(n);
    }
  }
  if (d===1) assert.equal(totals[1],0);
  console.log(JSON.stringify({X,d,squareIncidences:totals[0],nonSquareIncidences:totals[1],
    squareOnly:types[1],nonSquareOnly:types[2],both:types[3],disjointLower:consecutive.size}));
}
