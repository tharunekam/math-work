function evaluate() {
  const sites = Array.from({length: 9}, (_, i) => [2 * Math.floor(i / 3), 2 * (i % 3)]);
  const centres = [[0, 0], [2, 2], [-1, 3], [2, 6], [5, 1]];
  const squared = (a, b) => (a[0] - b[0]) ** 2 + (a[1] - b[1]) ** 2;
  const descending = a => [...new Set(a)].sort((x, y) => y - x);
  const masks = n => Array.from({length: 2 ** n}, (_, k) => k);
  const report = {cases: 0, selectedHits: 0, contestedHits: 0, privateHits: 0,
                  localizedTargets: 0, closestTies: 0, selectedZeroRadii: 0,
                  selectedRadiiOutsideGlobalRank: 0, sharpShellsAtK1: 0};
  const check = (p, label) => { if (!p) throw new Error(label); };
  for (const mask of masks(sites.length)) {
    const A = sites.filter((_, i) => (mask >> i) & 1);
    const values = centres.map(w => A.map(x => squared(x, w)));
    const spectra = values.map(descending);
    const global = descending(A.flatMap((x, i) => A.slice(i + 1).map(y => squared(x, y))));
    for (const chosen of masks(centres.length)) {
      const W = centres.map((_, i) => i).filter(i => (chosen >> i) & 1);
      for (let K = 1; K <= 4; K++) {
        for (let rule = 0; rule < 3; rule++) {
          const P = spectra.map((row, w) => row.slice(0, K).filter((_, i) =>
              rule === 0 || (rule === 1 ? (i + w) % 2 === 0 : i === (w + mask) % K)));
          const totalP = W.reduce((s, w) => s + P[w].length, 0);
          const contested = centres.map(() => []);
          for (const w of W) {
            report.selectedZeroRadii += Number(P[w].includes(0));
            report.selectedRadiiOutsideGlobalRank += P[w].filter(r => !global.slice(0, K).includes(r)).length;
          }
          let extras = 0, local = 0, localSize = 0, uniqueCount = 0, selected = 0;
          for (let x = 0; x < A.length; x++) {
            const hits = W.filter(w => P[w].includes(values[w][x]));
            extras += Math.max(0, hits.length - 1);
            selected += hits.length;
            if ((x + mask + chosen) % 3 !== 0) { local += hits.length; localSize++; }
            const min = Math.min(...hits.map(w => values[w][x]));
            const nearest = hits.filter(w => values[w][x] === min);
            if (nearest.length > 1) report.closestTies++;
            let keep = 0;
            for (const w of hits) {
              const other = hits.some(v => v !== w && values[v][x] <= values[w][x]);
              if (other) contested[w].push(values[w][x]);
              else keep++;
            }
            check(keep === Number(nearest.length === 1), "partition into contested and unique");
            uniqueCount += keep;
          }
          for (const w of W) {
            check(contested[w].length <= (4*K-2)*P[w].length, "individual contested row");
            for (const r of P[w]) {
              const q = contested[w].filter(s => s === r).length;
              check(q <= 4*K-2, "individual charged shell");
              if (K === 1 && q === 2) report.sharpShellsAtK1++;
            }
          }
          const contestedCount = W.reduce((s,w) => s + contested[w].length, 0);
          check(selected === uniqueCount + contestedCount, "reassembled partition");
          check(extras <= (4*K-2)*totalP, "excess incidence");
          check(local <= localSize + (4*K-2)*totalP, "localized incidence");
          report.cases++; report.selectedHits += selected; report.contestedHits += contestedCount;
          report.privateHits += uniqueCount; report.localizedTargets += localSize;
        }
      }
    }
  }
  return report;
}

console.log(JSON.stringify(evaluate(), null, 2));
