// Standalone generator for four-hole 15x15 corner patterns. No input files.
function enumerateCornerHoles(d, budget, cap = 200000000) {
  const w = d + 2,
    ts = [],
    avail = Array.from({
      length: w * w
    }, () => []),
    core = [];
  for (let r = 0; r < d; r++)
    for (let c = 0; c < d; c++) {
      core.push(r * w + c);
      for (const [a, b] of [
          [0, 0],
          [0, 2],
          [2, 0],
          [2, 2]
        ]) {
        const cells = new Set();
        for (let k = 0; k < 3; k++) {
          cells.add((r + a) * w + c + k);
          cells.add((r + k) * w + c + b)
        }
        if (![...cells].some(v => Math.floor(v / w) < d && v % w < d)) continue;
        let i = ts.length;
        ts.push([...cells]);
        for (const v of cells) avail[v].push(i)
      }
    }
  const filled = new Uint8Array(w * w),
    blocked = new Uint16Array(ts.length),
    holes = [],
    discovered = Array.from({
      length: budget + 1
    }, () => new Set());
  let nodes = 0;

  function change(v, delta) {
    filled[v] += delta;
    for (const i of avail[v]) blocked[i] += delta
  }

  function search() {
    if (++nodes > cap) throw Error('search cap');
    let candidates = null,
      pivot = -1;
    for (const v of core)
      if (!filled[v]) {
        const a = [];
        for (const i of avail[v])
          if (!blocked[i]) {
            a.push(i);
            if (candidates && a.length >= candidates.length) break
          } if (!candidates || a.length < candidates.length) {
          pivot = v;
          candidates = a;
          if (!a.length) break
        }
      }
    if (pivot < 0) {
      discovered[holes.length].add(holes.slice().sort((a, b) => a - b).join(','));
      return
    }
    for (const t of candidates) {
      for (const v of ts[t]) change(v, 1);
      search();
      for (const v of ts[t]) change(v, -1)
    }
    if (holes.length < budget) {
      holes.push(pivot);
      change(pivot, 1);
      search();
      change(pivot, -1);
      holes.pop()
    }
  }
  search();
  return {
    nodes,
    found: discovered.map(ss => [...ss].map(k => k.split(',').map(Number).map(v => [Math.floor(v / w), v % w])))
  }
}

function corner(d) {
  const w = d + 2,
    ts = [],
    opts = Array.from({
      length: w * w
    }, () => []),
    core = [];
  for (let i = 0; i < d; i++)
    for (let j = 0; j < d; j++) {
      core.push(i * w + j);
      for (let a of [0, 2])
        for (let b of [0, 2]) {
          let ps = new Set();
          for (let k = 0; k < 3; k++) {
            ps.add((i + a) * w + j + k);
            ps.add((i + k) * w + j + b)
          }
          if (![...ps].some(z => Math.floor(z / w) < d && z % w < d)) continue;
          const t = ts.length;
          ts.push([...ps]);
          for (let z of ps) opts[z].push(t)
        }
    }
  const occ = new Uint8Array(w * w),
    blocked = new Uint16Array(ts.length);
  let nodes = 0;

  function change(z, s) {
    occ[z] += s;
    for (let t of opts[z]) blocked[t] += s
  }

  function search() {
    nodes++;
    let best = null;
    for (let z of core) {
      if (occ[z]) continue;
      let ways = [];
      for (let t of opts[z])
        if (!blocked[t]) {
          ways.push(t);
          if (best && ways.length >= best.length) break
        } if (!best || ways.length < best.length) {
        best = ways;
        if (!ways.length) return false
      }
    }
    if (!best) return true;
    for (let t of best) {
      for (let z of ts[t]) change(z, 1);
      let ok = search();
      for (let z of ts[t]) change(z, -1);
      if (ok) return true
    }
    return false
  }
  return {
    count: () => nodes,
    accept(ps) {
      for (let [r, c] of ps) change(r * w + c, 1);
      let ok = search();
      for (let [r, c] of ps) change(r * w + c, -1);
      return ok
    }
  }
}
undefined
const c = enumerateCornerHoles(9, 4);
if (c.found[2].length !== 46) throw Error('9-corner pair cross-check failed');
const result = liftFour(c.found);
console.log(JSON.stringify({
  nine_nodes: c.nodes,
  nine_counts: c.found.map(x => x.length),
  ...result
}));
