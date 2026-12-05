// These are exactly the two finite fields used by the construction.
export function singleCopyGeometry(prime) {
  if (prime !== 5 && prime !== 7) throw Error("expected a supported prime, 5 or 7");
  const pointCount = prime * prime;
  const directions = Array.from({length: prime}, (_, slope) => [1, slope]);
  directions.push([0, 1]);
  const pairs = [];
  const triples = [];
  for (let a = 0; a < prime; a++) {
    for (let b = a + 1; b < prime; b++) {
      pairs.push([a, b]);
      for (let c = b + 1; c < prime; c++) triples.push([a, b, c]);
    }
  }
  const encode = points => points.reduce((code, point) => code * pointCount + point, 0);
  const rectangles = new Map();
  const fullSixGrids = new Set();
  let directionPairs = 0;
  for (let first = 0; first < directions.length; first++) {
    for (let second = first + 1; second < directions.length; second++) {
      const [a, b] = directions[first];
      const [c, d] = directions[second];
      const points = Array.from({length: prime}, (_, x) =>
        Array.from({length: prime}, (_, y) =>
          (a * x + c * y) % prime + prime * ((b * x + d * y) % prime)));
      if (new Set(points.flat()).size !== pointCount) throw Error("singular affine coordinates");
      directionPairs++;
      for (const xs of pairs) {
        for (const ys of pairs) {
          const vertices = xs.flatMap(x => ys.map(y => points[x][y])).sort((u, v) => u - v);
          const key = encode(vertices);
          if (rectangles.has(key)) throw Error("rectangle belongs to two direction pairs");
          rectangles.set(key, vertices);
        }
      }
      for (const two of pairs) {
        for (const three of triples) {
          for (const [xs, ys] of [[two, three], [three, two]]) {
            const vertices = xs.flatMap(x => ys.map(y => points[x][y])).sort((u, v) => u - v);
            const key = encode(vertices);
            if (fullSixGrids.has(key)) throw Error("six-label grid belongs to two direction pairs");
            fullSixGrids.add(key);
          }
        }
      }
    }
  }
  const countsOnFiveLabels = new Map();
  let fiveLabelIncidences = 0;
  let maxRectanglesOnFiveLabels = 0;
  for (const rectangle of rectangles.values()) {
    for (let extra = 0; extra < pointCount; extra++) {
      if (rectangle.includes(extra)) continue;
      const points = [...rectangle, extra].sort((a, b) => a - b);
      const key = encode(points);
      const count = (countsOnFiveLabels.get(key) || 0) + 1;
      countsOnFiveLabels.set(key, count);
      maxRectanglesOnFiveLabels = Math.max(maxRectanglesOnFiveLabels, count);
      fiveLabelIncidences++;
      if (count > 2) throw Error("five labels contain three rectangles");
    }
  }
  return {
    prime,
    pointCount,
    directionPairs,
    rectangles: rectangles.size,
    fiveLabelIncidences,
    fiveLabelSetsWithRectangles: countsOnFiveLabels.size,
    maxRectanglesOnFiveLabels,
    fullSixGrids: fullSixGrids.size,
    maxDirectionPairsPerSixGrid: 1,
  };
}
