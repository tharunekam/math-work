import fs from 'node:fs';
import {fileURLToPath} from 'node:url';
const read = file => JSON.parse(fs.readFileSync(fileURLToPath(new URL(file, import.meta.url)), 'utf8'));

function auditMeissel(rows, bound = 710000) {
  const flag = new Uint8Array(bound + 1).fill(1);
  flag[0] = flag[1] = 0;
  for (let p = 2; p * p <= bound; p++) {
    if (flag[p]) for (let n = p * p; n <= bound; n += p) flag[n] = 0;
  }
  const table = new Uint32Array(bound + 1), primes = [];
  const largestRoot = Math.ceil(Math.sqrt(rows.at(-1)[0]));
  for (let n = 1; n <= bound; n++) {
    table[n] = table[n-1] + flag[n];
    if (n <= largestRoot && flag[n]) primes.push(n);
  }
  const wheel = new Uint16Array(30030);
  for (let n = 1; n < wheel.length; n++) {
    wheel[n] = wheel[n-1] + Number([2, 3, 5, 7, 11, 13].every(p => n % p !== 0));
  }
  const all = [];
  for (const [x, rank] of rows) {
    let calls = 0, shortcuts = 0, wheelQueries = 0;
    function phi(t, i) {
      calls++;
      const p = primes[i];
      if (p === 13) {
        wheelQueries++;
        return Math.floor(t / 30030) * 5760 + wheel[t % 30030];
      }
      if (t < p) return Number(t > 0);
      if (t < (p+1) ** 2) {
        if (t > bound) throw Error("Missing square rank at " + t);
        shortcuts++;
        return 1 + table[t] - table[p];
      }
      return phi(t, i-1) - phi(Math.floor(t/p), i-1);
    }
    const y = Math.floor(Math.cbrt(x)), z = Math.floor(Math.sqrt(x));
    const rough = phi(x, table[y]-1);
    let quotientSum = 0, predecessorSum = 0, termCount = 0;
    for (let i = table[y]; primes[i] <= z; i++) {
      const q = Math.floor(x/primes[i]);
      if (q > bound) throw Error("Missing quotient rank at " + q);
      quotientSum += table[q];
      predecessorSum += i;
      termCount++;
    }
    const semiprimes = quotientSum - predecessorSum;
    if (rough + table[y] - 1 - semiprimes !== rank ||
        !(y**3 <= x && x < (y+1)**3 && z*z <= x && x < (z+1)**2)) {
      throw Error("Meissel rank or root error at " + x);
    }
    all.push({x,rank,y,z,pi_y:table[y],rough,quotient_sum:quotientSum,
      predecessor_sum:predecessorSum,semiprimes,term_count:termCount,
      phi_calls:calls,wheel_queries:wheelQueries,square_shortcuts:shortcuts});
  }
  const gaps = all.map((row,i) => ({preceding_gap:row.x-(i?all[i-1].x:0),...row}))
    .sort((a,b) => b.preceding_gap-a.preceding_gap);
  return {bound,all_817:all,anchors_64:gaps.slice(0,64).map(r=>({x:r.x,preceding_gap:r.preceding_gap}))};
}

const small = read('../16-17.json'), large = read('../18-19.json');
const rows = [...small.targets.flatMap(t => t.rows), ...large.rows['18'], ...large.rows['19']]
  .map(t => [t.argument - 1, t.rank]).sort((a,b) => a[0] - b[0]);
const proof = auditMeissel(rows);
const recorded = read('all-anchors.json');
if (JSON.stringify(proof) !== JSON.stringify(recorded.certificate)) throw Error('Certificate mismatch');
console.log(JSON.stringify({checked: proof.all_817.length, anchors: proof.anchors_64.length}));
