import { readFileSync } from 'node:fs';
import { cyclotomic } from './cyclotomic.mjs';

function checkCliques(rows, make) {
  const K = make(120),
    t = K.z(20),
    omega = K.z(40),
    cent = K.div(K.add(K.one, t), K.cn(3)),
    site = [K.zero, K.one, t],
    index = new Map(site.map((s, k) => [K.key(s), k])),
    labels = [];

  function include(v) {
    let id = index.get(K.key(v));
    if (id === undefined) {
      id = site.length;
      site.push(v);
      index.set(K.key(v), id)
    }
    return id
  }
  for (const [N, a, b] of rows) {
    const x = K.z(a * (120 / N)),
      y = K.z(b * (120 / N));
    const v = K.div(K.sub(t, y), K.sub(K.sub(K.one, x), y));
    const ids = [];
    let w = v;
    for (let i = 0; i < 3; i++) {
      ids.push(include(w));
      w = K.add(cent, K.mul(omega, K.sub(w, cent)))
    }
    if (!K.eq(w, v)) throw Error('rotation orbit');
    labels.push([N, a, b, ids])
  }
  let pairs = 0,
    cap = 0;
  const len = Array.from({
      length: site.length
    }, () => []),
    can = Array.from({
      length: site.length
    }, () => []);
  for (let i = 0; i < site.length; i++)
    for (let j = 0; j < i; j++) {
      const d = K.sub(site[i], site[j]),
        L = K.abs2(d);
      len[i][j] = K.key(L);
      const keep = K.inv(d).d === 1n;
      if (i >= 3 && j >= 3) {
        pairs++;
        if (keep) cap++
      }
      can[i][j] = keep;
      if (i < 3 || j < 3)
        if (!keep) throw Error('anchor inverse')
    }
  const hist = {},
    min = {},
    winners = [];
  let visited = 0,
    largest = 0;

  function visit(chosen, cand) {
    const n = chosen.length;
    visited++;
    largest = Math.max(largest, n);
    const freq = new Map();
    for (let i = 0; i < n; i++)
      for (let j = 0; j < i; j++) {
        const d = len[chosen[i]][chosen[j]];
        freq.set(d, 1 + (freq.get(d) || 0))
      }
    const R = [...freq.values()].filter(f => f <= n).length;
    hist[n] = (hist[n] || 0) + 1;
    min[n] = Math.min(min[n] ?? 1000, R);
    if (n >= 5 && R < 2) winners.push(chosen);
    for (let k = 0; k < cand.length; k++) {
      const v = cand[k];
      visit([...chosen, v], cand.slice(k + 1).filter(w => can[w][v]))
    }
  }
  visit([0, 1, 2], site.slice(3).map((_, i) => i + 3));
  return {
    field_order: 120,
    sites_including_anchors: site.length,
    extra_pairs: pairs,
    pairs_with_integral_inverse: cap,
    cliques_including_anchors: visited,
    largest_sites: largest,
    configurations_by_size: hist,
    minimum_rare_by_size: min,
    exceptions: winners,
    labels
  }
}

const input = JSON.parse(readFileSync(new URL('./unit-sites.json', import.meta.url), 'utf8'));
console.log(JSON.stringify(checkCliques(input.rows, cyclotomic),null,2));
