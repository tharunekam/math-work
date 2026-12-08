// node small-eleven-sectors.mjs SIDE
// Generalizes the 18-square anchor-sector partition in W9061613 support commit
// 79854d494377bf21e0288efc1d5e1d5d3ee1ee82 to unequal reflected rectangles.
function sectorCatalog(rx, cy, cap) {
  const w = cy + 2,
    req = (1 << cy) - 1,
    used = new Uint32Array(rx + 2),
    ways = Array.from({
      length: rx * cy
    }, () => []),
    extra = [],
    fringe = [];
  for (let x = 0; x < rx; x++)
    for (let y = 0; y < cy; y++)
      for (const a of [0, 2])
        for (const b of [0, 2]) {
          const m = 1 << (y + b),
            rows = [m, m, m];
          rows[a] = 7 << y;
          const t = [x, ...rows];
          let seen = false;
          for (let i = 0; i < 3 && x + i < rx; i++)
            for (let j = y; j < Math.min(cy, y + 3); j++)
              if (rows[i] & (1 << j)) {
                ways[(x + i) * cy + j].push(t);
                seen = true
              }
          if (!seen) extra.push(t)
        }
  for (let i = 0; i <= cy; i++) fringe.push([rx, i]);
  for (let i = 0; i < rx; i++) fringe.push([i, cy]);
  const free = t => !(used[t[0]] & t[1] || used[t[0] + 1] & t[2] || used[t[0] + 2] & t[3]);
  const put = t => {
    for (let i = 0; i < 3; i++) used[t[0] + i] ^= t[i + 1]
  };
  const sets = new Map();
  let nodes = 0,
    solutions = 0;

  function save() {
    const v = (used[rx] & req) + 2 ** cy * (used[rx + 1] & req),
      c = (used[rx] >> cy) + 4 * (used[rx + 1] >> cy);
    let h = 0;
    for (let i = 0; i < rx; i++) {
      if (used[i] & (1 << cy)) h += 2 ** i;
      if (used[i] & (1 << (cy + 1))) h += 2 ** (rx + i)
    }
    const key = h + ':' + v;
    if (!sets.has(key)) sets.set(key, [h, v, 0]);
    sets.get(key)[2] |= 1 << c;
    solutions++
  }

  function extras(i, need, local) {
    if (need === 0) {
      if (local >= 2) save();
      return
    }
    if (i === fringe.length || need > fringe.length - i || need + local < 2) return;
    extras(i + 1, need, local);
    const [x, y] = fringe[i], bit = 1 << y;
    if (!(used[x] & bit)) {
      used[x] ^= bit;
      extras(i + 1, need - 1, local + (x < 9 && y < 9 ? 1 : 0));
      used[x] ^= bit
    }
  }

  function terminal(i, need, local) {
    if (i === extra.length) {
      extras(0, need, local);
      return
    }
    terminal(i + 1, need, local);
    const t = extra[i];
    if (free(t)) {
      put(t);
      terminal(i + 1, need, local);
      put(t)
    }
  }

  function visit(need, local) {
    nodes++;
    if (need + local < 2) return;
    let sel = null,
      where = -1;
    for (let x = 0; x < rx; x++) {
      let missing = req & ~used[x];
      while (missing) {
        const y = 31 - Math.clz32(missing & -missing);
        missing &= missing - 1;
        const choices = [];
        for (const t of ways[x * cy + y])
          if (free(t)) {
            choices.push(t);
            if (sel && choices.length >= sel.length) break
          } if (!sel || choices.length < sel.length) {
          sel = choices;
          where = x * cy + y
        }
        if (!sel.length) break
      }
      if (sel && !sel.length) break
    }
    if (where < 0) {
      terminal(0, need, local);
      return
    }
    for (const t of sel) {
      put(t);
      visit(need, local);
      put(t)
    }
    if (need) {
      const x = Math.floor(where / cy),
        y = where % cy,
        v = 1 << y;
      used[x] ^= v;
      visit(need - 1, local + (x < 9 && y < 9 ? 1 : 0));
      used[x] ^= v
    }
  }
  visit(cap, 0);
  return {
    rx,
    cy,
    cap,
    nodes,
    solutions,
    fronts: [...sets.values()]
  }
}

function demands(rx, ry, cx, cy, ne, sw, se) {
  const mate = (m, d) => {
    let base = 2 ** d,
      rest = base * base - 1 - m;
    return (rest % base) * base + Math.floor(rest / base)
  };
  const flip = (c, x, y) => {
    let out = 0;
    for (let i = 0; i < 2; i++)
      for (let j = 0; j < 2; j++)
        if (c & (1 << (2 * i + j))) out |= 1 << (2 * (x ? 1 - i : i) + (y ? 1 - j : j));
    return out
  };
  const centers = Array.from({
    length: 16
  }, (_, k) => [flip(k, 0, 1), flip(k, 1, 0), flip(k, 1, 1)]);
  const by = (arr, idx) => {
    let m = new Map();
    for (const v of arr) {
      if (!m.has(v[idx])) m.set(v[idx], []);
      m.get(v[idx]).push(v)
    }
    return m
  };
  const north = by(ne, 1),
    west = by(sw, 0),
    targets = new Map();
  let pairs = 0,
    nonconflict = 0;
  for (const e of se) {
    const nn = north.get(mate(e[1], cy)),
      ww = west.get(mate(e[0], ry));
    if (!nn || !ww) continue;
    for (const a of nn)
      for (const b of ww) {
        pairs++;
        const h = mate(a[0], rx),
          v = mate(b[1], cx);
        let m = 0;
        for (let k = 0; k < 16; k++)
          if (e[2] & (1 << k))
            for (let s = 0; s < 16; s++)
              if (a[2] & (1 << s))
                for (let t = 0; t < 16; t++)
                  if (b[2] & (1 << t)) {
                    const c = centers[k][2],
                      d = centers[s][0],
                      f = centers[t][1];
                    if (!(c & d) && !(c & f) && !(d & f)) m |= 1 << (15 ^ (c | d | f))
                  }
        if (m) {
          nonconflict++;
          const key = h + ':' + v;
          if (!targets.has(key)) targets.set(key, [h, v, 0]);
          targets.get(key)[2] |= m
        }
      }
  }
  return {
    pairs,
    nonconflict,
    targets: [...targets.values()]
  }
}

function exactTarget(rx, cy, holes, h, v, center) {
  const req = (1 << cy) - 1,
    goal = new Uint32Array(rx + 2),
    rows = new Uint32Array(rx + 2);
  for (let x = 0; x < rx; x++) goal[x] = req + (((h >> x) & 1) << cy) + (((h >> (rx + x)) & 1) << (cy + 1));
  goal[rx] = (v & req) + ((center & 3) << cy);
  goal[rx + 1] = (v >> cy) + ((center >> 2) << cy);
  let area = 0;
  for (let k of goal)
    while (k) {
      area++;
      k &= k - 1
    }
  if (area < holes || (area - holes) % 5) return {
    yes: false,
    nodes: 0
  };
  const by = Array.from({
    length: (rx + 2) * (cy + 2)
  }, () => []);
  for (let x = 0; x < rx; x++)
    for (let y = 0; y < cy; y++)
      for (const a of [0, 2])
        for (const b of [0, 2]) {
          const mask = 1 << (y + b),
            m = [mask, mask, mask];
          m[a] = 7 << y;
          if (m.some((u, k) => u & ~goal[x + k])) continue;
          const t = [x, ...m];
          for (let k = 0; k < 3; k++)
            for (let j = y; j <= y + 2; j++)
              if (m[k] & (1 << j)) by[(x + k) * (cy + 2) + j].push(t)
        }
  const free = t => !(rows[t[0]] & t[1] || rows[t[0] + 1] & t[2] || rows[t[0] + 2] & t[3]);
  const set = t => {
    for (let i = 0; i < 3; i++) rows[t[0] + i] ^= t[i + 1]
  };
  let nodes = 0;

  function visit(remaining, inNine) {
    nodes++;
    if (remaining + inNine < 2) return false;
    let best = 10000,
      sel = null,
      point = -1,
      allow = false;
    for (let x = 0; x < rx + 2; x++) {
      let missing = goal[x] & ~rows[x];
      while (missing) {
        const y = 31 - Math.clz32(missing & -missing);
        missing &= missing - 1;
        const ok = remaining > 0 && x <= rx && y <= cy;
        const opts = by[x * (cy + 2) + y].filter(free);
        const n = opts.length + (ok ? 1 : 0);
        if (!n) return false;
        if (n < best) {
          best = n;
          sel = opts;
          allow = ok;
          point = x * (cy + 2) + y
        }
        if (best === 1) break
      }
      if (best === 1) break
    }
    if (point < 0) return !remaining && inNine >= 2;
    for (const t of sel) {
      set(t);
      const yes = visit(remaining, inNine);
      set(t);
      if (yes) return true
    }
    if (allow) {
      const x = Math.floor(point / (cy + 2)),
        y = point % (cy + 2),
        bit = 1 << y;
      rows[x] ^= bit;
      const yes = visit(remaining - 1, inNine + (x < 9 && y < 9 ? 1 : 0));
      rows[x] ^= bit;
      if (yes) return true
    }
    return false
  }
  return {
    yes: visit(holes, 0),
    nodes
  }
}

function solveSector(a, b, c, d, k, other, ne, sw, se, nw) {
  const dem = demands(a, b, c, d, ne, sw, se);
  let tries = 0,
    live = 0,
    nodes = 0;
  const by = new Map(nw ? nw.map(r => [r[0] + ':' + r[1], r[2]]) : []);
  for (const [h, v, mask] of dem.targets) {
    if (nw) {
      if ((by.get(h + ':' + v) || 0) & mask) live++;
      continue
    }
    for (let center = 0; center < 16; center++)
      if (mask & (1 << center)) {
        tries++;
        const r = exactTarget(a, c, k, h, v, center);
        nodes += r.nodes;
        if (r.yes) live++
      }
  }
  return {
    dims: [a, b, c, d],
    k,
    other,
    threeSectorCombinations: dem.pairs,
    centerDisjoint: dem.nonconflict,
    demands: dem.targets.length,
    tries,
    nodes,
    live
  }
}

function finiteEleven(n) {
  const small = Math.floor((n - 2) / 2),
    large = n - 2 - small,
    dimensions = [...new Set([small, large])],
    catalog = new Map();

  function fronts(x, y, k) {
    const key = [x, y, k].join(':');
    if (!catalog.has(key)) catalog.set(key, sectorCatalog(x, y, k));
    return catalog.get(key).fronts;
  }
  const reports = [];
  for (const [k, q] of [
      [5, [2, 2, 2]],
      [4, [3, 2, 2]],
      [4, [2, 3, 2]],
      [4, [2, 2, 3]],
      [3, [3, 3, 2]]
    ]) {
    for (const a of dimensions)
      for (const c of dimensions) {
        const b = n - 2 - a,
          d = n - 2 - c;
        const r = solveSector(a, b, c, d, k, q, fronts(a, d, q[0]), fronts(b, c, q[1]), fronts(b, d, q[2]), k ===
          3 ? fronts(a, c, 3) : null);
        if (r.live) throw Error('complete covering with eleven holes');
        reports.push(r);
      }
  }
  return {
    n,
    catalog: [...catalog].map(([k, r]) => ({
      k,
      nodes: r.nodes,
      solutions: r.solutions,
      boundaries: r.fronts.length
    })),
    reports
  };
}
const n = Number(process.argv[2]);
if (![19, 21, 24, 26, 29].includes(n)) throw Error('supported finite side expected');
console.log(JSON.stringify(finiteEleven(n)));
