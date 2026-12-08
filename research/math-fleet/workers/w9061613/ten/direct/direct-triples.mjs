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


/** Share identical ordered-list subproofs across every invalid three-hole profile. */
export function tripleCertificate(first, stop, accepted, pairs9, emit = () => {}) {
  const d = 15;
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

  const allowed = new Set(accepted.map(p => p.map(([x, y]) => 15 * x + y).sort((x, y) => x - y).join(',')));
  const ix9 = a => 15 * Math.floor(a / 9) + a % 9;
  const flat = p => w * Math.floor(p / 15) + p % 15;
  const outside = [];
  for (let p = 0; p < 225; p++)
    if (Math.floor(p / 15) >= 9 || p % 15 >= 9) outside.push(p);
  const shallow = new Set(pairs9.map(pair => pair.map(([x, y]) => 9 * x + y).join(",")));
  let processed = 0,
    ordinary = 0;
  const profiles = [];
  for (let a = first; a < stop; a++) {
    const row = [];
    for (let b = a + 1; b < 81; b++) {
      const x = ix9(a),
        y = ix9(b),
        inside = [];
      for (let c = b + 1; c < 81; c++) inside.push(ix9(c));
      for (const z of (shallow.has(a + "," + b) ? [...inside, ...outside] : inside)) {
        processed++;
        const points = [x, y, z].sort((u, v) => u - v);
        if (allowed.has(points.join(','))) {
          row.push(-1);
          ordinary++;
          continue;
        }
        for (const p of points) mark(flat(p), 1);
        const id = search(0);
        for (const p of points) mark(flat(p), -1);
        if (id < 0) throw Error('unexpected feasible profile ' + points.join(','));
        row.push(id);
      }
    }
    profiles.push(row);
    emit({
      first: a,
      profiles: row.length,
      visits,
      nodes: nodes.length
    });
  }
  return {
    depth: d,
    first,
    stop,
    processed,
    accepted: ordinary,
    visits,
    deepest,
    nodes,
    profiles
  };
}

if (typeof process !== 'undefined' && process.argv[1]?.endsWith('direct-triples.mjs')) {
  const { readFileSync, writeFileSync } = await import('node:fs');
  const [tripleFile, pairFile, output] = process.argv.slice(2);
  const accepted = JSON.parse(readFileSync(tripleFile, 'utf8')).triples;
  const pairs9 = JSON.parse(readFileSync(pairFile, 'utf8')).nine_feasible_pairs;
  const result = tripleCertificate(0, 81, accepted, pairs9);
  writeFileSync(output, JSON.stringify(result) + '\n');
  const { nodes, profiles, ...counts } = result;
  console.log(JSON.stringify({ ...counts, unique_nodes: nodes.length }));
}
