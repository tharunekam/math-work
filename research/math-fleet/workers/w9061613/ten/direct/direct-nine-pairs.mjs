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

export function ninePairCertificate(accepted) {
  const {
    w,
    area,
    tiles,
    at,
    required: region
  } = geometry(15);
  const d = 9,
    required = region.filter(p => Math.floor(p / w) < 9 && p % w < 9);
  const blocked = new Uint16Array(tiles.length),
    occupied = new Uint8Array(area);
  const counts = at.map(a => a.length);
  const intern = new Map(),
    nodes = [],
    roots = [];
  const allowed = new Set(accepted.map(pair => pair.map(([x, y]) => 9 * x + y).join(',')));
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

if (typeof process !== 'undefined' && process.argv[1]?.endsWith('direct-nine-pairs.mjs')) {
  const { readFileSync, writeFileSync } = await import('node:fs');
  const [pairsFile, output] = process.argv.slice(2);
  const accepted = JSON.parse(readFileSync(pairsFile, 'utf8')).nine_feasible_pairs;
  const result = ninePairCertificate(accepted);
  writeFileSync(output, JSON.stringify(result) + '\n');
  console.log(JSON.stringify({ visits: result.visits, unique_nodes: result.nodes.length }));
}
