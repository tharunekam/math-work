export function geometry(d) {
  const w = d + 2,
    area = w * w;
  const tiles = [],
    at = Array.from({
      length: area
    }, () => []),
    required = [];
  for (let r = 0; r < d; r++)
    for (let c = 0; c < d; c++) {
      required.push(w * r + c);
      for (const a of [0, 2])
        for (const b of [0, 2]) {
          const cells = new Set();
          for (let k = 0; k < 3; k++) {
            cells.add(w * (r + a) + c + k);
            cells.add(w * (r + k) + c + b);
          }
          const points = [...cells].sort((x, y) => x - y);
          if (!points.some(p => Math.floor(p / w) < d && p % w < d)) continue;
          for (const p of points) at[p].push(tiles.length);
          tiles.push(points);
        }
    }
  return {
    w,
    area,
    tiles,
    at,
    required
  };
}

export function doubleCertificate(d) {
  const {
    w,
    area,
    tiles,
    at,
    required
  } = geometry(d);
  const blocked = new Uint16Array(tiles.length),
    occupied = new Uint8Array(area);
  const counts = at.map(a => a.length);
  const intern = new Map(),
    nodes = [],
    roots = [];
  const allowed = new Set(['0,2', '0,18', '3,29', '21,27']);
  let visits = 0,
    deepest = 0;

  function mark(point, delta) {
    occupied[point] += delta;
    for (const i of at[point]) {
      const old = blocked[i];
      blocked[i] += delta;
      if (old === 0 || blocked[i] === 0)
        for (const p of tiles[i]) counts[p] -= delta;
    }
  }

  function search(depth) {
    visits++;
    deepest = Math.max(depth, deepest);
    let pivot = -1,
      best = Infinity;
    for (const p of required)
      if (!occupied[p] && counts[p] < best) {
        pivot = p;
        best = counts[p];
        if (best === 0) break;
      }
    if (pivot === -1) return -1;
    const children = [];
    for (const i of at[pivot])
      if (!blocked[i]) {
        for (const p of tiles[i]) mark(p, 1);
        const child = search(depth + 1);
        for (const p of tiles[i]) mark(p, -1);
        if (child === -1) return -1;
        children.push(child);
      }
    const key = [pivot, ...children].join(',');
    if (intern.has(key)) return intern.get(key);
    const id = nodes.length;
    nodes.push([pivot, ...children]);
    intern.set(key, id);
    return id;
  }
  const index = i => Math.floor(i / 9) * w + i % 9;
  for (let i = 0; i < 81; i++)
    for (let j = i + 1; j < 81; j++) {
      if (allowed.has([i, j].join(','))) continue;
      mark(index(i), 1);
      mark(index(j), 1);
      const id = search(0);
      if (id < 0) throw Error('valid unexpected ' + i + ',' + j);
      roots.push([i, j, id]);
      mark(index(j), -1);
      mark(index(i), -1);
    }
  return {
    depth: d,
    rows: w,
    required: required.length,
    tiles: tiles.length,
    visits,
    deepest,
    nodes,
    roots
  };
}
export function replayDouble(c) {
  const d = c.depth,
    w = d + 2,
    at = Array.from({
      length: w * w
    }, () => []);
  const bit = p => 1n << BigInt(p);
  let pieces = 0;
  for (let i = 0; i < d; i++)
    for (let j = 0; j < d; j++)
      for (let a = 0; a < 2; a++)
        for (let b = 0; b < 2; b++) {
          const cells = new Set();
          for (let k = 0; k < 3; k++) {
            cells.add((i + 2 * a) * w + j + k);
            cells.add((i + k) * w + j + 2 * b);
          }
          if (![...cells].some(v => Math.floor(v / w) < d && v % w < d)) continue;
          const shape = [...cells].reduce((s, p) => s | bit(p), 0n);
          for (const p of cells) at[p].push(shape);
          pieces++;
        }
  let calls = 0;

  function walk(node, used) {
    const [pivot, ...children] = c.nodes[node];
    if (Math.floor(pivot / w) >= d || pivot % w >= d || (used & bit(pivot)) !== 0n) throw Error(
      'occupied or noncore pivot');
    const moves = at[pivot].filter(t => (t & used) === 0n);
    if (children.length !== moves.length) throw Error('child count');
    calls++;
    for (let i = 0; i < moves.length; i++) {
      if (children[i] >= node) throw Error('non-descending');
      walk(children[i], used | moves[i]);
    }
  }
  const ok = [
    [0, 2],
    [0, 18],
    [3, 29],
    [21, 27]
  ];
  const table = new Map(c.roots.map(([a, b, r]) => [a * 81 + b, r]));
  const point = x => Math.floor(x / 9) * w + x % 9;
  let rejects = 0;
  for (let a = 0; a < 81; a++)
    for (let b = a + 1; b < 81; b++) {
      if (ok.some(pair => pair[0] === a && pair[1] === b)) continue;
      const root = table.get(a * 81 + b);
      if (root === undefined) throw Error('missing pair');
      walk(root, bit(point(a)) | bit(point(b)));
      rejects++;
    }
  if (calls !== c.visits || pieces !== c.tiles || rejects !== c.roots.length) throw Error('counts differ');
  return {
    rejected_pairs: rejects,
    allowed_row_major: ok,
    cells: 225,
    pieces,
    nodes: calls,
    unique_nodes: c.nodes.length,
    maximum_depth: c.deepest,
    verdict: 'all 3236 excluded pairs have a complete exact-cover refutation'
  };
}

if (typeof process !== 'undefined' && process.argv[1]?.endsWith('direct-double.mjs')) {
  const { writeFileSync } = await import('node:fs');
  const cert = doubleCertificate(15);
  const result = replayDouble(cert);
  if (process.argv[2]) writeFileSync(process.argv[2], JSON.stringify(cert) + '\n');
  console.log(JSON.stringify(result, null, 2));
}
