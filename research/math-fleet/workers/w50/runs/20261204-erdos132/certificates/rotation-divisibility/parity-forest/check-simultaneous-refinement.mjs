// Refine all blocks by the same distance-compatible bit. When the reduced matrix has full rank, verify its signed rooted-forest expansion.
const audit = function audit() {
  let seed = 123849;

  function rand() {
    seed = (Math.imul(1664525, seed) + 1013904223) >>> 0;
    return seed
  }
  const universe = [];
  for (let i = -2; i <= 2; i++)
    for (let j = -2; j <= 2; j++)
      if (Math.max(Math.abs(i), Math.abs(j), Math.abs(i - j)) <= 2) universe.push([i, j]);
  let configurationCount = 0,
    staged = 0,
    stalls = 0,
    complete = 0,
    multiblock = 0,
    maxDepth = 0,
    checkedLabels = 0;
  const sizes = {},
    families = {
      G: {
        complete: 0,
        stalls: 0
      },
      E: {
        complete: 0,
        stalls: 0
      }
    };
  const mul = ([a, b], [c, d]) => [a * c - b * d, a * d + b * c - b * d];
  let terms = 0,
    expansions = 0;

  function run(s, kind) {
    const n = s.length,
      edges = [];
    for (let i = 1; i < n; i++)
      for (let j = 0; j < i; j++) {
        const a = s[i][0] - s[j][0],
          b = s[i][1] - s[j][1],
          N = kind === 'E' ? a * a - a * b + b * b : a * a + b * b;
        edges.push([i, j, a, b, N])
      }
    const multiplicities = new Map();
    for (const e of edges) multiplicities.set(e[4], 1 + (multiplicities.get(e[4]) || 0));
    const seen = [],
      blockIndex = Array(n).fill(0);
    for (let depth = 0;; depth++) {
      const ids = [...new Set(blockIndex)],
        root = ids.map(k => blockIndex.indexOf(k)),
        free = blockIndex.map((_, i) => i).filter(i => !root.includes(i));
      if (!free.length) {
        complete++;
        families[kind].complete++;
        if (seen.length !== depth || 2 ** depth < n) throw Error('tree count');
        break
      }
      const labelEdges = new Map(),
        rows = [],
        pivot = [],
        N = free.length,
        columnIndex = new Map(free.map((v, k) => [v, k]));
      const bit = (v) => columnIndex.has(v) ? (1 << columnIndex.get(v)) : 0;
      for (const e of edges) {
        let [i, j, a, b, d] = e;
        if (blockIndex[i] !== blockIndex[j]) continue;
        if (!labelEdges.has(d)) {
          labelEdges.set(d, e);
          continue
        }
        const f = labelEdges.get(d);
        let u = bit(i) ^ bit(j) ^ bit(f[0]) ^ bit(f[1]);
        for (let k = N - 1; k >= 0; k--)
          if ((u >> k) & 1) {
            if (pivot[k]) u ^= pivot[k];
            else {
              pivot[k] = u;
              rows.push([e, f]);
              break
            }
          }
      }
      if (rows.length === N) {
        stalls++;
        families[kind].stalls++;
        if (kind === 'G') throw Error('Gaussian parity refinement stalled');
        if (ids.length > 1) multiblock++;
        let weight = 0,
          total = [0n, 0n];
        for (let m = 0; m < 2 ** N; m++) {
          expansions++;
          const adj = Array.from({
              length: n
            }, () => []),
            factor = [];
          for (let k = 0; k < N; k++) {
            const [e, f] = rows[k], yes = (m >> k) & 1, sample = yes ? f : e;
            adj[sample[0]].push([sample[1], k, -1]);
            adj[sample[1]].push([sample[0], k, 1]);
            let [x, y] = kind === 'E' ? mul([e[2], e[3]], [f[2] - f[3], -f[3]]) : [e[2] * f[2] +
              e[3] * f[3], e[3] * f[2] - e[2] * f[3]
            ];
            factor.push(yes ? [-BigInt(x), -BigInt(y)] : [BigInt(e[4]), 0n])
          }
          const q = [...root],
            vis = new Set(q),
            childColumns = [],
            rowSigns = [];
          for (let a = 0; a < q.length; a++)
            for (const [t, k, sig] of adj[q[a]])
              if (!vis.has(t)) {
                q.push(t);
                vis.add(t);
                childColumns[k] = columnIndex.get(t);
                rowSigns[k] = sig
              }
      if (q.length !== n) continue;
          weight++;
          let sig = rowSigns.reduce((a, b) => a * b, 1);
          for (let i = 0; i < N; i++)
            for (let j = 0; j < i; j++)
              if (childColumns[j] > childColumns[i]) sig = -sig;
          let val = [BigInt(sig), 0n];
          for (const p of factor) val = kind === 'E' ? mul(val, p) : [val[0] * p[0] - val[1] * p[
            1], val[1] * p[0] + val[0] * p[1]];
          total[0] += val[0];
          total[1] += val[1]
        }
        if (weight % 2 !== 1 || weight < 3 || total[0] || total[1]) throw Error('forest');
        terms += weight;
        break
      }
      let bits;
      for (let v = 1; v < 2 ** N; v++) {
        let ok = true;
        for (const r of pivot)
          if (r) {
            let k = v & r,
              t = 0;
            while (k) {
              k &= k - 1;
              t ^= 1
            }
            if (t) {
              ok = false;
              break
            }
          }
      if (ok) {
          bits = v;
          break
        }
      }
      if (!bits) throw Error('missing bit');
      const old = [...blockIndex];
      for (let i = 0; i < n; i++) blockIndex[i] = blockIndex[i] * 2 + (bits & bit(i) ? 1 : 0);
      const grade = new Set(edges.filter(e => old[e[0]] === old[e[1]] && blockIndex[e[0]] !== blockIndex[e[1]])
        .map(e => e[4]));
      if (!grade.size) throw Error('empty');
      for (const e of edges)
        if (grade.has(e[4]) && !(old[e[0]] === old[e[1]] && blockIndex[e[0]] !== blockIndex[e[1]])) throw Error(
          'split label');
      const d = Math.max(...grade);
      if (seen.includes(d) || multiplicities.get(d) > n) throw Error('rarity');
      seen.push(d);
      checkedLabels += grade.size;
      staged++;
      maxDepth = Math.max(maxDepth, depth + 1)
    }
    configurationCount++;
    sizes[n] = (sizes[n] || 0) + 1
  }
  for (let k = 0; k < 2600; k++) {
    const n = 3 + rand() % 8,
      sample = new Set();
    while (sample.size < n) sample.add(rand() % universe.length);
    const s = [...sample].map(j => universe[j]);
    run(s, 'E');
    run(s, 'G')
  }
  return {
    families,
    configurations: configurationCount,
    stage_splits: staged,
    max_depth: maxDepth,
    first_split_labels: checkedLabels,
    singleton_partitions: complete,
    stalled_partitions: stalls,
    stalls_after_first_split: multiblock,
    forest_determinant_choices: expansions,
    nonzero_signed_forest_terms: terms,
    by_size: sizes
  }
};
console.log(JSON.stringify(audit(), null, 2));
