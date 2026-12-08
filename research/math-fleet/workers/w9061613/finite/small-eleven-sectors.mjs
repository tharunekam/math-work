import {
  sectorCatalog,
  solveSector
} from './sector-tools.mjs';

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
