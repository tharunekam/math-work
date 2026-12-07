export const componentRelease = (() => {
  function components(side, labels, tiles) {
    const cells = new Uint16Array(side * side);
    for (let index = 0; index < tiles.length; index++) {
      const [, x, y, width, height] = tiles[index];
      for (let row = y; row < y + height; row++) {
        for (let column = x; column < x + width; column++) {
          const cell = row * side + column;
          if (cells[cell]) throw new Error("overlapping input");
          cells[cell] = index + 1;
        }
      }
    }
    const visited = new Uint8Array(cells.length);
    const queue = new Int32Array(cells.length);
    const result = [];
    for (let start = 0; start < cells.length; start++) {
      if (cells[start] || visited[start]) continue;
      let head = 0;
      let tail = 1;
      queue[0] = start;
      visited[start] = 1;
      let left = side;
      let right = 0;
      let bottom = side;
      let top = 0;
      const boundary = new Set();
      while (head < tail) {
        const cell = queue[head++];
        const x = cell % side;
        const y = Math.floor(cell / side);
        left = Math.min(left, x);
        right = Math.max(right, x + 1);
        bottom = Math.min(bottom, y);
        top = Math.max(top, y + 1);
        const neighbors = [];
        if (x > 0) neighbors.push(cell - 1);
        if (x + 1 < side) neighbors.push(cell + 1);
        if (y > 0) neighbors.push(cell - side);
        if (y + 1 < side) neighbors.push(cell + side);
        for (const neighbor of neighbors) {
          if (cells[neighbor]) {
            boundary.add(cells[neighbor] - 1);
          } else if (!visited[neighbor]) {
            visited[neighbor] = 1;
            queue[tail++] = neighbor;
          }
        }
      }
      const area = tail;
      const width = right - left;
      const height = top - bottom;
      let sums = 1n;
      const cap = (1n << BigInt(area + 1)) - 1n;
      const eligible = labels.filter(label =>
        label * (label + 1) <= area &&
        ((label <= width && label + 1 <= height) ||
         (label + 1 <= width && label <= height)));
      for (const label of eligible) {
        sums = (sums | (sums << BigInt(label * (label + 1)))) & cap;
      }
      const possibleArea = !!((sums >> BigInt(area)) & 1n);
      result.push({ area, box: [left, bottom, width, height],
        boundary: [...boundary].sort((a, b) => a - b), eligible,
        requiresBoundaryMove: !possibleArea });
    }
    return result;
  }

  function search(side, labels, initial, pack, iterations, seed) {
    const holes = components(side, labels, initial);
    const clauses = holes.filter(hole => hole.requiresBoundaryMove).map(hole => hole.boundary);
    let randomState = seed >>> 0;
    const random = () => {
      randomState = (Math.imul(randomState, 1664525) + 1013904223) >>> 0;
      return randomState / 4294967296;
    };
    let bestCount = initial.length;
    let bestArea = initial.reduce((sum, tile) => sum + tile[3] * tile[4], 0);
    let answer = null;
    const pool = [];
    const improvements = [];
    const releaseHistogram = {};
    let done = 0;
    for (; done < iterations && !answer; done++) {
      const removed = new Set();
      let uncovered = clauses.slice();
      while (uncovered.length) {
        const counts = new Map();
        for (const clause of uncovered) {
          for (const index of clause) counts.set(index, (counts.get(index) || 0) + 1);
        }
        if (!counts.size) throw new Error("empty mandatory boundary");
        const ranked = [...counts].map(([index, count]) => ({
          index,
          score: count * (0.25 + random()) /
            Math.pow(initial[index][0] + 1, random() * 0.4)
        })).sort((a, b) => b.score - a.score);
        const chosen = ranked[0].index;
        removed.add(chosen);
        uncovered = uncovered.filter(clause => !clause.includes(chosen));
      }
      const target = Math.min(initial.length, removed.size + Math.floor(random() * 15));
      while (removed.size < target) removed.add(Math.floor(random() * initial.length));
      releaseHistogram[removed.size] = (releaseHistogram[removed.size] || 0) + 1;
      const fixed = initial.filter((_, index) => !removed.has(index));
      const metric = Math.floor(random() * 5);
      const settings = {
        metric,
        noise: random() * 60,
        jitter: random() * (metric === 2 ? side : 20),
        edge: random() * (metric === 2 ? side : 5)
      };
      const candidate = pack(side, labels, random, settings, fixed);
      if (candidate.area > bestArea || candidate.placed.length > bestCount) {
        bestArea = Math.max(bestArea, candidate.area);
        bestCount = Math.max(bestCount, candidate.placed.length);
        improvements.push({ iteration: done, count: candidate.placed.length,
          area: candidate.area, missing: candidate.missing, removed: [...removed] });
      }
      if (candidate.placed.length >= initial.length &&
          !pool.some(row => row.missing.join(",") === candidate.missing.join(",") &&
            row.placed.slice(-5).join("|") === candidate.placed.slice(-5).join("|"))) {
        pool.push(candidate);
        pool.sort((a, b) => b.area - a.area);
        if (pool.length > 30) pool.pop();
      }
      if (!candidate.missing.length) answer = candidate;
    }
    return { side, seed, done, bestCount, bestArea, holes, mandatoryClauses: clauses.length,
      releaseHistogram, improvements, pool, answer };
  }
  return { components, search };
})();
