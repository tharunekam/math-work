// node finite/small-nine-seams.mjs SUPPORT_PROFILES_DIRECTORY
// The two-cell seam and the coupled local-boundary enumeration generalize W9061613
// support commit 3b8929bdfda1fbafe200df6694db12325c0207fd.
import path from 'node:path';
import {
  pathToFileURL
} from 'node:url';
const [support] = process.argv.slice(2);
const {
  strip
} = await import(pathToFileURL(path.resolve(support, 'signed-transfer.mjs')));

function cornerJointsAt(n, points, limit = 3000000) {
  const w = n + 2,
    req = 2 ** n - 1,
    base = 2 ** w,
    rows = new Uint32Array(w),
    holeRows = new Uint32Array(w),
    available = Array.from({
      length: n * n
    }, () => []),
    optional = [];
  for (const [x, y] of points) {
    rows[x] |= 1 << y;
    holeRows[x] |= 1 << y
  }
  for (let x = 0; x < n; x++)
    for (let y = 0; y < n; y++)
      for (const a of [0, 1])
        for (const b of [0, 1]) {
          const masks = [1 << (y + 2 * b), 1 << (y + 2 * b), 1 << (y + 2 * b)];
          masks[2 * a] = 7 << y;
          if (masks.some((m, r) => holeRows[x + r] & m)) continue;
          const t = [x, ...masks];
          let used = false;
          for (let r = 0; r < 3 && x + r < n; r++)
            for (let j = y; j < Math.min(n, y + 3); j++)
              if (masks[r] & (1 << j)) {
                available[(x + r) * n + j].push(t);
                used = true
              }
          if (!used) optional.push(t);
        }
  const clear = t => !((rows[t[0]] & t[1]) || (rows[t[0] + 1] & t[2]) || (rows[t[0] + 2] & t[3]));
  const toggle = t => {
    for (let i = 0; i < 3; i++) rows[t[0] + i] ^= t[i + 1]
  };
  const joints = new Map();
  let nodes = 0,
    count = 0;

  function terminal(i) {
    if (i < optional.length) {
      terminal(i + 1);
      const t = optional[i];
      if (clear(t)) {
        toggle(t);
        terminal(i + 1);
        toggle(t)
      }
      return
    }
    count++;
    let ca = 0,
      cb = 0;
    for (let i = 0; i < w; i++) {
      if (rows[i] & (1 << n)) ca |= 1 << i;
      if (rows[i] & (1 << (n + 1))) cb |= 1 << i
    }
    const vertical = rows[n] * base + rows[n + 1],
      horizontal = ca * base + cb;
    joints.set(vertical + ':' + horizontal, [vertical, horizontal]);
  }

  function visit() {
    if (++nodes > limit) throw Error('corner joint node cap');
    let opts = null;
    for (let x = 0; x < n; x++) {
      let missing = req & ~rows[x];
      while (missing) {
        const y = 31 - Math.clz32(missing & -missing);
        missing &= missing - 1;
        const cand = available[x * n + y].filter(clear);
        if (!cand.length) return;
        if (opts === null || cand.length < opts.length) opts = cand;
        if (opts.length === 1) break
      }
      if (opts?.length === 1) break
    }
    if (!opts) {
      terminal(0);
      return
    }
    for (const t of opts) {
      toggle(t);
      visit();
      toggle(t)
    }
  }
  visit();
  return {
    nodes,
    enumerated: count,
    optional: optional.length,
    joints: [...joints.values()]
  };
}

function seamAtSide(patterns, half, side) {
  const z = strip(half),
    req = 2 ** half - 1,
    base = 2 ** (half + 2);

  function wanted(p) {
    const front = z.prefix(p, side - half - 2),
      out = new Set();
    let h0 = 0,
      h1 = 0;
    for (const [x, y] of p) {
      if (x === side - half - 1) h0 |= 1 << y;
      else if (x === side - half - 2) h1 |= 1 << y
    }
    for (const k of front) {
      const rx = Math.floor(k / base),
        ry = k % base;
      if ((rx & h1) || (ry & h0)) continue;
      for (let i = 0; i < 4; i++)
        for (let j = 0; j < 4; j++) {
          const a = (req & ~ry & ~h0) | (i << half),
            b = (req & ~rx & ~h1) | (j << half);
          if (!((a & ry) || (b & rx))) out.add(a * base + b);
        }
    }
    return out;
  }
  return patterns.map(p => [wanted(p), wanted(p.map(([x, y]) => [y, x]))]);
}

function threeDouble(pairs, joints, half, side) {
  const wanted = seamAtSide(pairs, half, side),
    reports = [];
  for (let se = 0; se < pairs.length; se++)
    for (const [v, h] of joints[se].joints) {
      const ne = [],
        sw = [];
      for (let i = 0; i < pairs.length; i++) {
        if (wanted[i][0].has(v)) ne.push(i);
        if (wanted[i][1].has(h)) sw.push(i)
      }
      for (const a of ne)
        for (const b of sw) reports.push({
          ne: a,
          sw: b,
          se,
          v,
          h
        });
    }
  return reports;
}

const ninePairs = [];
for (let a = 0; a < 81; a++)
  for (let b = a + 1; b < 81; b++) {
    const p = [a, b].map(x => [Math.floor(x / 9), x % 9]);
    if (cornerJointsAt(9, p).joints.length) ninePairs.push(p);
  }
const reports = [];
for (const n of [22, 23, 27, 28]) {
  const half = Math.floor(n / 2),
    pairs = [],
    joints = [];
  for (const p of ninePairs) {
    const c = cornerJointsAt(half, p);
    if (c.joints.length) {
      pairs.push(p);
      joints.push(c)
    }
  }
  const candidates = threeDouble(pairs, joints, half, n);
  if (candidates.length) throw Error('mutually compatible ordinary corners remain');
  reports.push({
    n,
    half,
    pairs,
    jointCounts: joints.map(x => x.joints.length),
    joints: joints.reduce((s, j) => s + j.joints.length, 0),
    candidates
  });
}
console.log(JSON.stringify({
  ninePairs,
  reports
}));
