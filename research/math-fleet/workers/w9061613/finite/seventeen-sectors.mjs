import {
  sectorCatalog,
  solveSector
} from './sector-tools.mjs';

// The 17-square board has 15 possible starting anchor indices in each axis.
// Its two rectangular sectors per axis own seven or eight anchor indices.
// The holes are assigned to the adjacent eight- or nine-cell quadrant.
function seventeen() {
  const stored = new Map();

  function get(x, y, k) {
    const key = [x, y, k].join(':');
    if (!stored.has(key)) stored.set(key, sectorCatalog(x, y, k, 0));
    return stored.get(key).fronts
  }
  for (const x of [7, 8])
    for (const y of [7, 8])
      if (get(x, y, 0).length) throw Error('empty-hole quadrant is feasible');
  const reports = [];
  // Orient one quadrant of maximal quota to the northwest. Each other quota
  // is at least one by the four checked zero-hole catalogs. Its maximum is
  // three because four plus four plus one plus one exceeds nine.
  for (let k = 3; k <= 6; k++)
    for (let i = 1; i <= 3; i++)
      for (let j = 1; j <= 3; j++) {
        const l = 9 - k - i - j;
        if (l < 1 || l > 3) continue;
        for (const a of [7, 8])
          for (const c of [7, 8]) {
            const b = 15 - a,
              d = 15 - c;
            const r = solveSector(a, b, c, d, k, [i, j, l], get(a, d, i), get(b, c, j), get(b, d, l), k === 3 ?
              get(a, c, 3) : null, 0);
            if (r.live) throw Error('complete nine-hole board');
            reports.push(r);
          }
      }
  return {
    n: 17,
    catalog: [...stored].map(([k, v]) => ({
      k,
      nodes: v.nodes,
      fullSelections: v.solutions,
      interfaces: v.fronts.length
    })),
    reports
  };
}
console.log(JSON.stringify(seventeen()));
