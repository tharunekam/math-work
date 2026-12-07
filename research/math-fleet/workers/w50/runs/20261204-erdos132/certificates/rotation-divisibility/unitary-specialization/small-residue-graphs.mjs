function finiteGraphs(maxSites) {
  const rows = [];
  for (let sites = 1; sites <= maxSites; sites++) {
    const pairs = [];
    for (let x = 0; x < sites; x++) {
      for (let y = x + 1; y < sites; y++) pairs.push([x, y]);
    }
    const row = { sites, graphs: 0, overfull: 0, triangleFreeWithoutK23: 0,
      overfullTriangleFreeWithoutK23: 0, overfullFourWithoutFiveEdges: 0 };
    for (let mask = 0; mask < 2 ** pairs.length; mask++) {
      row.graphs++;
      const neighbors = Array.from({ length: sites }, () => new Set());
      let edges = 0;
      for (let k = 0; k < pairs.length; k++) {
        if ((mask & (1 << k)) === 0) continue;
        const [x, y] = pairs[k];
        neighbors[x].add(y);
        neighbors[y].add(x);
        edges++;
      }
      let triangle = false;
      let hasK23 = false;
      for (const [x, y] of pairs) {
        let common = 0;
        for (const z of neighbors[x]) if (neighbors[y].has(z)) common++;
        if (neighbors[x].has(y) && common > 0) triangle = true;
        if (common > 2) hasK23 = true;
      }
      if (!triangle && !hasK23) row.triangleFreeWithoutK23++;
      if (edges > sites) {
        row.overfull++;
        if (!triangle && !hasK23) row.overfullTriangleFreeWithoutK23++;
        if (sites <= 4 && (sites !== 4 || edges < 5)) row.overfullFourWithoutFiveEdges++;
      }
    }
    if (row.overfullTriangleFreeWithoutK23 || row.overfullFourWithoutFiveEdges) {
      throw Error('Graph obstruction failed at ' + sites);
    }
    rows.push(row);
  }
  const equilateralRoots = {};
  for (const p of [2, 3, 5]) {
    equilateralRoots[p] = Array.from({length: p}, (_, x) => x).filter(x => (x*x-x+1)%p === 0);
  }
  if (equilateralRoots[5].length) throw Error('Unexpected root modulo five');
  return {simpleGraphs: rows.reduce((s,r) => s+r.graphs,0), counts: rows, equilateralRoots};
}

console.log(JSON.stringify(finiteGraphs(5), null, 2));
