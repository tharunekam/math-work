const histograms = [];
for (let n0 = 0; n0 <= 12; n0++) {
  for (let n1 = 0; n1 <= 12 - n0; n1++) {
    for (let n2 = 0; n2 <= 12 - n0 - n1; n2++) {
      for (let n3 = 0; n3 <= 12 - n0 - n1 - n2; n3++) {
        for (let n4 = 0; n4 <= 12 - n0 - n1 - n2 - n3; n4++) {
          const n5 = 12 - n0 - n1 - n2 - n3 - n4;
          if (n2 + 3 * n3 + 6 * n4 + 10 * n5 !== 90) continue;
          const arcs = n1 + 2 * n2 + 3 * n3 + 4 * n4 + 5 * n5;
          if (n5 < 6 || 2 * n3 > n4 + 6 * n2 || arcs < 45 ||
              arcs > 52 || n0 + n1 > 3 || n0 + n1 === 2) {
            throw Error("Histogram inequality failed");
          }
          histograms.push([n0, n1, n2, n3, n4, n5]);
        }
      }
    }
  }
}
if (histograms.length !== 11) throw Error("Unexpected histogram count");
console.log(JSON.stringify({ histograms, count: histograms.length,
  minimumFiveRows: Math.min(...histograms.map(h => h[5])),
  minimumArcs: Math.min(...histograms.map(h => h.reduce((sum, n, d) => sum + n * d, 0))),
  maximumArcs: Math.max(...histograms.map(h => h.reduce((sum, n, d) => sum + n * d, 0)))
}, null, 2));
