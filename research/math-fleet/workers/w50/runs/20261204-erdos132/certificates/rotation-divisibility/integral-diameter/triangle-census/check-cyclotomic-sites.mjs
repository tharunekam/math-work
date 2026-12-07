import { readFileSync } from 'node:fs';
import { cyclotomic } from './cyclotomic.mjs';

function checkSites(rows, field) {
  const cache = new Map(),
    out = [],
    why = {},
    conduct = {};
  for (const [N, a, b] of rows) {
    if (!cache.has(N)) cache.set(N, field(N));
    const k = cache.get(N),
      t = k.z(N / 6),
      x = k.z(a),
      y = k.z(b),
      D = k.sub(k.sub(k.one, x), y);
    let reason = 'accepted';
    if (k.eq(D, k.zero)) reason = 'zero denominator';
    else {
      const p = k.div(k.sub(t, y), D),
        diffs = [p, k.sub(p, k.one), k.sub(p, t)];
      if (diffs.some(z => k.eq(z, k.zero))) reason = 'anchor';
      else {
        const invs = diffs.map(k.inv);
        if (invs.some(u => u.d !== 1n)) reason = 'nonintegral reciprocal';
        else if (diffs.some((v, i) => diffs.some((_, j) => k.mul(v, invs[j]).d !== 1n))) reason =
          'nonunit spoke ratio';
        else {
          const u = k.neg(k.div(diffs[1], diffs[0])),
            v = k.neg(k.div(diffs[2], diffs[0])),
            q1 = k.div(u, k.sigma(u, -1)),
            q2 = k.div(v, k.sigma(v, -1));
          if (!k.eq(x, k.mul(t, q2)) || !k.eq(y, k.div(k.mul(k.sigma(t, -1), q2), q1))) throw Error(
            'inverse phase');
          out.push([N, a, b]);
          conduct[N] = (conduct[N] || 0) + 1
        }
      }
    }
    why[reason] = (why[reason] || 0) + 1
  }
  return {
    count: rows.length,
    accepted: out.length,
    by_conductor: conduct,
    reasons: why,
    rows: out
  }
}

const input = JSON.parse(readFileSync(new URL('./phase-grid.json', import.meta.url), 'utf8'));
console.log(JSON.stringify(checkSites(input.rows, cyclotomic),null,2));
