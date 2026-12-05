// Exact finite search for a nonempty independent stopping family on the original simplex.
// Run with node finite_stopping_search.mjs. Bit i records vertex i in each face.
function independentStoppingSearch(m, p, nodeLimit) {
  const max = (1 << m) - 1, inside = (1 << (p + 1)) - 1;
  const pop = n => { let c = 0; for (; n; n &= n - 1) c++; return c; };
  const faces = Array.from({ length: max + 1 }, (_, i) => i);
  const ridges = faces.filter(f => pop(f) === p), tops = faces.filter(f => pop(f) === p + 1);
  const columns = tops.map(t => ridges.map((s,i) => (s & t) === s ? i : -1).filter(i => i >= 0));
  const rows = ridges.map(s => tops.reduce((mask, t, i) => (s & t) === s ? mask | (1n << BigInt(i)) : mask, 0n));
  const stats = { nodes: 0, rankContradictions: 0, isolatedColumns: 0, forcedYes: 0, forcedNo: 0 };
  const reduced = (v, basis) => {
    for (let j = basis.length - 1; v && j >= 0; j--) if ((v & (1n << BigInt(j))) && basis[j]) v ^= basis[j];
    return v;
  };
  const solve = (colors, basis) => {
    if (++stats.nodes > nodeLimit) throw Error("limit");
    while (true) {
      for (let i = 0; i < colors.length; i++) if (colors[i] === 1) {
        const v = reduced(rows[i], basis);
        if (!v) { stats.rankContradictions++; return null; }
        basis[v.toString(2).length - 1] = v; colors[i] = 2;
      }
      for (let i = 0; i < colors.length; i++) if (colors[i] === 0 && !reduced(rows[i], basis)) {
        colors[i] = -1; stats.forcedNo++;
      }
      let best = null, forced = false;
      for (const col of columns) {
        let count = 0; const options = [];
        for (const i of col) { if (colors[i] > 0) count++; else if (colors[i] === 0) options.push(i); }
        if (count !== 1) continue;
        if (!options.length) { stats.isolatedColumns++; return null; }
        if (options.length === 1) { colors[options[0]] = 1; stats.forcedYes++; forced = true; break; }
        if (best === null || options.length < best.length) best = options;
      }
      if (forced) continue;
      if (best === null) return ridges.filter((_, i) => colors[i] > 0);
      for (const i of best) {
        const next = colors.slice(); next[i] = 1;
        const found = solve(next, basis.slice());
        if (found) return found;
        colors[i] = -1;
      }
      return null;
    }
  };
  const cases = [];
  for (let h = 3; h <= p + 1; h += 2) {
    const colors = new Int8Array(ridges.length);
    const chosen = new Set(Array.from({length:h},(_,i)=>inside ^ (1 << i)));
    for (let i=0;i<ridges.length;i++) if ((ridges[i] & inside) === ridges[i]) colors[i]=chosen.has(ridges[i]) ? 1 : -1;
    const found=solve(colors, Array(tops.length).fill(0n));
    cases.push({h,found}); if(found)break;
  }
  return {m,p,k:m-p,cases,stats};
}

for (const [m,p] of [[7,3],[8,3]]) {
  process.stdout.write(JSON.stringify(independentStoppingSearch(m,p,200000))+"\n");
}
