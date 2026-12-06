export function normalizedRectangleDonors(rectangles, maxLabel = 64) {
  function gcd(a, b) {
    while (b) [a, b] = [b, a % b];
    return a;
  }
  const donors = new Map();
  let regions = 0;
  function add(width, height, tiles) {
    const divisor = tiles.map(t => t[0]).reduce(gcd);
    const largest = Math.max(...tiles.map(t => t[0])) / divisor;
    if (largest > maxLabel) return;
    if (width % divisor || height % divisor ||
        tiles.some(row => row.some(value => value % divisor))) {
      throw new Error("Nonintegral domino donor normalization");
    }
    const normalized = tiles.map(row => row.map(value => value / divisor));
    for (let multiple = 1; multiple * largest <= maxLabel; multiple++) {
      const w = width * multiple / divisor;
      const h = height * multiple / divisor;
      const cells = normalized.map(row => row.map(value => value * multiple));
      const mask = cells.reduce((m, t) => m | (1n << BigInt(t[0] - 1)), 0n);
      const key = Math.min(w, h) + "/" + Math.max(w, h) + "/" + mask.toString(16);
      if (!donors.has(key)) donors.set(key, { w, h, tiles: cells });
    }
  }
  for (const rectangle of rectangles) {
    const { w, h, tiles } = rectangle;
    add(w, h, tiles);
    const xs = [...new Set(tiles.flatMap(t => [t[1], t[1] + t[3]]))].sort((a, b) => a - b);
    const ys = [...new Set(tiles.flatMap(t => [t[2], t[2] + t[4]]))].sort((a, b) => a - b);
    const vertical = xs.map(x => {
      const prefix = [0];
      for (let j = 0; j + 1 < ys.length; j++) {
        const crosses = tiles.some(([, u, v, width, height]) =>
          u < x && x < u + width && v <= ys[j] && ys[j + 1] <= v + height);
        prefix.push(prefix.at(-1) + Number(crosses));
      }
      return prefix;
    });
    const horizontal = ys.map(y => {
      const prefix = [0];
      for (let i = 0; i + 1 < xs.length; i++) {
        const crosses = tiles.some(([, u, v, width, height]) =>
          v < y && y < v + height && u <= xs[i] && xs[i + 1] <= u + width);
        prefix.push(prefix.at(-1) + Number(crosses));
      }
      return prefix;
    });
    for (let left = 0; left + 1 < xs.length; left++) {
      for (let right = left + 1; right < xs.length; right++) {
        const possibleY = ys.map((_, j) => j).filter(j =>
          horizontal[j][right] === horizontal[j][left]);
        for (let bottomIndex = 0; bottomIndex + 1 < possibleY.length; bottomIndex++) {
          for (let topIndex = bottomIndex + 1; topIndex < possibleY.length; topIndex++) {
            const bottom = possibleY[bottomIndex];
            const top = possibleY[topIndex];
            if (vertical[left][top] !== vertical[left][bottom] ||
                vertical[right][top] !== vertical[right][bottom]) continue;
            const cells = tiles.filter(([, x, y]) =>
              xs[left] <= x && x < xs[right] && ys[bottom] <= y && y < ys[top]);
            if (cells.length <= 1 || cells.length === tiles.length) continue;
            regions++;
            add(xs[right] - xs[left], ys[top] - ys[bottom],
              cells.map(([k, x, y, width, height]) =>
                [k, x - xs[left], y - ys[bottom], width, height]));
          }
        }
      }
    }
  }
  return { inputs: rectangles.length, regions, donors: [...donors.values()] };
}
