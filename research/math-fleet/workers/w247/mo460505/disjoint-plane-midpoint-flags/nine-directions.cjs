'use strict';

// Run with Node.js. This enumerates partial maps of the two STS(13) models.
function nineDirectionCensus() {
  const points = Array.from({length: 13}, (_, i) => i);
  const cyclic = [];
  for (const i of points) {
    for (const base of [[0, 1, 4], [0, 2, 7]]) {
      cyclic.push(base.map(x => (x + i) % 13).sort((a, b) => a - b));
    }
  }
  const removed = new Set(['0,1,4', '0,2,7', '2,4,9', '1,7,9']);
  const noncyclic = cyclic.filter(line => !removed.has(line.join(',')))
    .concat([[1, 4, 9], [2, 7, 9], [0, 1, 7], [0, 2, 4]]);
  function table(lines) {
    const product = points.map(x => points.map(y => x === y ? x : -1));
    for (const [a, b, c] of lines) {
      for (const [i, j, k] of [[a, b, c], [b, c, a], [c, a, b]]) {
        if (product[i][j] !== -1) throw new Error('Repeated pair in a local model');
        product[i][j] = product[j][i] = k;
      }
    }
    if (product.some(row => row.includes(-1))) throw new Error('Missing pair in a local model');
    return product;
  }

  // The noncollinear ordered triple 0,1,2 generates each of the two models.
  // A proposed image of this triple determines at most one automorphism.
  function automorphisms(product) {
    const maps = [];
    for (const a of points) for (const b of points) for (const c of points) {
      if (a === b || b === c || c === a || product[a][b] === c) continue;
      const f = new Int8Array(13).fill(-1);
      [f[0], f[1], f[2]] = [a, b, c];
      const used = new Set([a, b, c]);
      let consistent = true;
      let changed = true;
      while (changed && consistent) {
        changed = false;
        for (const i of points) for (let j = 0; j < i; j++) {
          if (f[i] < 0 || f[j] < 0) continue;
          const s = product[i][j], t = product[f[i]][f[j]];
          if (f[s] >= 0) {
            if (f[s] !== t) consistent = false;
          } else if (used.has(t)) {
            consistent = false;
          } else {
            f[s] = t;
            used.add(t);
            changed = true;
          }
        }
      }
      if (consistent && used.size === 13) maps.push(f);
    }
    if (!maps.some(f => points.every(i => f[i] === i))) throw new Error('Triple failed to generate');
    return maps;
  }

  function subsetOrbits(product, group) {
    const seen = new Set(), representatives = [];
    for (let mask = 0; mask < (1 << 13); mask++) {
      if (seen.has(mask)) continue;
      const selected = points.filter(i => mask & (1 << i));
      if (selected.length !== 9) continue;
      for (const f of group) {
        seen.add(selected.reduce((image, i) => image | (1 << f[i]), 0));
      }
      const degree = points.map(i =>
        selected.filter(j => j !== i && (mask & (1 << product[i][j]))).length / 2);
      // Prefer a forced third point once two endpoints of its local line are set.
      const order = [];
      const remaining = selected.slice();
      while (remaining.length) {
        function priority(i) {
          const forced = order.filter(j => order.includes(product[i][j])).length;
          return 10 * forced + degree[i];
        }
        remaining.sort((i, j) => priority(j) - priority(i));
        order.push(remaining.shift());
      }
      const signature = selected.map(i => degree[i]).sort().join(',');
      representatives.push({mask, degree, order, signature});
    }
    if (seen.size !== 715) throw new Error('Incomplete nine-subset census');
    return representatives;
  }

  function compatible(source, target, P, R) {
    const f = new Int8Array(13).fill(-1), inverse = new Int8Array(13).fill(-1);
    const usedThirds = points.map(() => new Uint8Array(13));
    function search(step) {
      if (step === 9) return true;
      const a = source.order[step];
      for (const b of target.order) {
        if (inverse[b] >= 0 || source.degree[a] !== target.degree[b]) continue;
        let consistent = true;
        const newThirds = [];
        for (let i = 0; i < step; i++) {
          const x = source.order[i], s = P[a][x], t = R[b][f[x]];
          const sourceInside = Boolean(source.mask & (1 << s));
          const targetInside = Boolean(target.mask & (1 << t));
          if (sourceInside !== targetInside ||
              (f[s] >= 0 && f[s] !== t) || (inverse[t] >= 0 && inverse[t] !== s)) {
            consistent = false;
            break;
          }
          if (!sourceInside) {
            if (usedThirds[s][t]) { consistent = false; break; }
            // At this step s cannot repeat, by cancellation at the fixed point a.
            newThirds.push([s, t]);
          }
        }
        if (!consistent) continue;
        for (const [s, t] of newThirds) usedThirds[s][t] = 1;
        f[a] = b;
        inverse[b] = a;
        if (search(step + 1)) return true;
        f[a] = inverse[b] = -1;
        for (const [s, t] of newThirds) usedThirds[s][t] = 0;
      }
      return false;
    }
    return search(0);
  }

  const tables = [cyclic, noncyclic].map(table);
  const groups = tables.map(automorphisms);
  const orbits = tables.map((product, i) => subsetOrbits(product, groups[i]));
  const names = ['cyclic', 'noncyclic'], pairs = [];
  for (let i = 0; i < 2; i++) for (let j = i; j < 2; j++) {
    let degreeCompatible = 0;
    const byInternalLines = {};
    for (const u of orbits[i]) for (const v of orbits[j]) {
      if (u.signature !== v.signature) continue;
      degreeCompatible++;
      if (!compatible(u, v, tables[i], tables[j])) continue;
      const lines = u.order.reduce((sum, x) => sum + u.degree[x], 0) / 3;
      byInternalLines[lines] = (byInternalLines[lines] || 0) + 1;
    }
    pairs.push({source: names[i], target: names[j], degreeCompatible, byInternalLines});
  }
  const result = {groupOrders: groups.map(group => group.length),
    nineSubsetOrbits: orbits.map(group => group.length), pairs};
  if (JSON.stringify(pairs.map(x => x.byInternalLines)) !==
      '[{"7":1,"8":2},{"8":2},{"7":1,"8":23}]') throw new Error('Unexpected partial-map census');
  return result;
}

console.log(JSON.stringify(nineDirectionCensus(), null, 2));
