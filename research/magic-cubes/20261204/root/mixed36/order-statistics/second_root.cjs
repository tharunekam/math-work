"use strict";

function checkSecondRoot() {
  const H = 100000;
  const B = 6000;
  const cube = n => n * n * n;
  const gap = (x, h) => h * (3 * x * (x + h) + h * h);
  const minimum = gap(H, 1);

  function lowerRoot(G, h) {
    if (G % h !== 0) return null;
    const numerator = 4 * (G / h) - h * h;
    if (numerator <= 0 || numerator % 3 !== 0) return null;
    const square = numerator / 3;
    const n = Math.round(Math.sqrt(square));
    if (n * n !== square || (n - h) % 2 !== 0) return null;
    const x = (n - h) / 2;
    return x > 0 && gap(x, h) === G ? x : null;
  }

  const possibleHighWidths = [];
  for (let h = 1; h <= H; h++) {
    const smallest = gap(H + 1 - h, h);
    if (smallest >= cube(B)) break;
    possibleHighWidths.push([h, smallest]);
  }
  const intervals = [
    { maxB: 4000, candidatePairs: 0, pairsWithHighMatch: 0 },
    { maxB: 6000, candidatePairs: 0, pairsWithHighMatch: 0 }
  ];
  const triples = [];
  for (let b = 2; b <= B; b++) {
    const interval = intervals.find(row => b <= row.maxB);
    for (let a = 1; a < b; a++) {
      const G = cube(b) - cube(a);
      if (G < minimum) break;
      interval.candidatePairs++;
      const hasHigh = possibleHighWidths.some(([h, smallest]) => {
        if (G < smallest) return false;
        const x = lowerRoot(G, h);
        return x !== null && x + h > H;
      });
      if (!hasHigh) continue;
      interval.pairsWithHighMatch++;

      const pairs = [];
      for (let h = 1; cube(h) < G; h++) {
        const x = lowerRoot(G, h);
        if (x !== null && x > b) pairs.push([x, x + h]);
      }
      pairs.sort((p, q) => p[0] - q[0]);
      for (let i = 0; i < pairs.length; i++) {
        for (let j = i + 1; j < pairs.length; j++) {
          const p = pairs[i], q = pairs[j];
          if (q[1] > H && p[1] !== q[0]) triples.push({ G, pairs: [[a, b], p, q] });
        }
      }
    }
  }
  return { H, B, minGap: minimum, intervals, triples };
}

process.stdout.write(JSON.stringify(checkSecondRoot(), null, 2) + "\n");
