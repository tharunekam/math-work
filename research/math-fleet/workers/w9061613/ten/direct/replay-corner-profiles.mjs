export function replayCornerData(certificate, cases, depth) {
  const width = 17,
    at = Array.from({
      length: width * width
    }, () => []);
  const masks = new Set();
  for (let i = 0; i < 15; i++)
    for (let j = 0; j < 15; j++)
      for (let a = 0; a < 2; a++)
        for (let b = 0; b < 2; b++) {
          const cells = new Set();
          for (let s = 0; s < 3; s++) {
            cells.add((i + 2 * a) * width + j + s);
            cells.add((i + s) * width + j + 2 * b);
          }
          if (![...cells].some(p => Math.floor(p / width) < 15 && p % width < 15)) continue;
          const mask = [...cells].reduce((x, p) => x | (1n << BigInt(p)), 0n);
          if (masks.has(mask)) throw Error('duplicate physical tile');
          masks.add(mask);
          for (const p of cells) at[p].push(mask);
        }
  let rows = 0,
    visits = 0,
    depthSeen = 0;

  function reject(root, used, level) {
    if (!Number.isInteger(root) || root < 0 || root >= certificate.nodes.length) throw Error('invalid root');
    const [p, ...child] = certificate.nodes[root];
    if (Math.floor(p / width) >= depth || p % width >= depth || used & (1n << BigInt(p))) throw Error(
      'invalid pivot');
    const legal = at[p].filter(t => (t & used) === 0n);
    if (legal.length !== child.length) throw Error('illegal choice coverage');
    visits++;
    depthSeen = Math.max(depthSeen, level);
    for (let k = 0; k < legal.length; k++) {
      if (child[k] >= root) throw Error('cycle');
      reject(child[k], used | legal[k], level + 1);
    }
  }
  for (const {
      root,
      points
    }
    of cases) {
    const used = points.reduce((u, [x, y]) => u | (1n << BigInt(17 * x + y)), 0n);
    reject(root, used, 0);
    rows++;
  }
  if (visits !== certificate.visits || depthSeen !== certificate.deepest) throw Error(
    'canonical node visits differ');
  return {
    rows,
    visits,
    max_depth: depthSeen,
    unique_nodes: certificate.nodes.length,
    physical_tiles: masks.size
  };
}

export function* pairsCases(cert, table) {
  const accepted = new Set(table.map(pair => pair.map(([x, y]) => 9 * x + y).join(',')));
  let at = 0;
  for (let a = 0; a < 81; a++)
    for (let b = a + 1; b < 81; b++) {
      if (accepted.has(a + ',' + b)) continue;
      const [i, j, root] = cert.roots[at++];
      if (i !== a || j !== b) throw Error('wrong pair key');
      yield {
        root,
        points: [a, b].map(t => [Math.floor(t / 9), t % 9])
      };
    }
  if (at !== cert.roots.length) throw Error('trailing pair roots');
}

export function* tripleCases(cert, pairSet, tripleTable) {
  const accepted = new Set(tripleTable.map(trip => trip.map(([x, y]) => 15 * x + y).sort((x, y) => x - y).join(
    ',')));
  const pairs = new Set(pairSet.map(pair => pair.map(([x, y]) => 9 * x + y).join(',')));
  let total = 0,
    allowed = 0;
  for (let a = cert.first; a < cert.stop; a++) {
    const row = cert.profiles[a - cert.first];
    let pos = 0;
    for (let b = a + 1; b < 81; b++) {
      const inner = x => 15 * Math.floor(x / 9) + x % 9;
      const eligible = [];
      for (let c = b + 1; c < 81; c++) eligible.push(inner(c));
      if (pairs.has(a + ',' + b))
        for (let s = 0; s < 225; s++)
          if (Math.floor(s / 15) >= 9 || s % 15 >= 9) eligible.push(s);
      for (const s of eligible) {
        const pts = [inner(a), inner(b), s].sort((x, y) => x - y);
        const root = row[pos++];
        total++;
        if (accepted.has(pts.join(','))) {
          if (root !== -1) throw Error('accepted triple not labelled');
          allowed++;
          continue;
        }
        yield {
          root,
          points: pts.map(t => [Math.floor(t / 15), t % 15])
        };
      }
    }
    if (pos !== row.length) throw Error('extra triple root');
  }
  if (total !== cert.processed || allowed !== cert.accepted) throw Error('triple table mismatch');
}
