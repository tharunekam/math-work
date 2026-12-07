import { fileURLToPath } from "node:url";
import fs from "node:fs";

export function orientationNeighbours(board, maxLabel = 126) {
  function gcd(a, b) {
    a = a < 0n ? -a : a;
    b = b < 0n ? -b : b;
    while (b) [a, b] = [b, a % b];
    return a;
  }
  function fraction(n, d = 1n) {
    n = BigInt(n);
    d = BigInt(d);
    if (!d) throw new Error("Zero rational denominator");
    if (d < 0n) { n = -n; d = -d; }
    const common = gcd(n, d);
    return [n / common, d / common];
  }
  const zero = fraction(0);
  const add = (a, b) => fraction(a[0] * b[1] + b[0] * a[1], a[1] * b[1]);
  const sub = (a, b) => fraction(a[0] * b[1] - b[0] * a[1], a[1] * b[1]);
  const mul = (a, b) => fraction(a[0] * b[0], a[1] * b[1]);
  const div = (a, b) => fraction(a[0] * b[1], a[1] * b[0]);
  const equal = (a, b) => a[0] === b[0] && a[1] === b[1];
  const scale = (a, k) => fraction(a[0] * BigInt(k), a[1]);

  // Vertices are connected horizontal boundary segments. Each domino supplies
  // one edge with doubled conductance 1 or 4.
  const levels = new Map();
  for (const [, x, y, width, height] of board.tiles) {
    for (const level of [y, y + height]) {
      if (!levels.has(level)) levels.set(level, []);
      levels.get(level).push([x, x + width]);
    }
  }
  const vertices = [];
  for (const [y, intervals] of [...levels].sort((a, b) => a[0] - b[0])) {
    intervals.sort((a, b) => a[0] - b[0] || a[1] - b[1]);
    let segment = null;
    for (const [left, right] of intervals) {
      if (segment && left <= segment.right) segment.right = Math.max(segment.right, right);
      else {
        segment = { y, left, right };
        vertices.push(segment);
      }
    }
  }
  function vertexAt(y, left, right) {
    const index = vertices.findIndex(v => v.y === y && v.left <= left && right <= v.right);
    if (index < 0) throw new Error("Missing horizontal boundary segment");
    return index;
  }
  const edges = board.tiles.map(([label, x, y, width, height]) => {
    const c = 2 * width / height;
    if (c !== 1 && c !== 4) throw new Error("Expected a domino");
    return { label, x, y, width, height, c,
      u: vertexAt(y, x, x + width), v: vertexAt(y + height, x, x + width) };
  });
  const bottom = vertexAt(0, 0, board.side);
  const top = vertexAt(board.side, 0, board.side);
  const interior = vertices.map((_, i) => i).filter(i => i !== bottom && i !== top);
  const index = new Map(interior.map((v, i) => [v, i]));
  const count = interior.length;
  const matrix = Array.from({ length: count }, () => Array(count).fill(0));
  for (const edge of edges) {
    for (const vertex of [edge.u, edge.v]) {
      if (index.has(vertex)) matrix[index.get(vertex)][index.get(vertex)] += edge.c;
    }
    if (index.has(edge.u) && index.has(edge.v)) {
      matrix[index.get(edge.u)][index.get(edge.v)] -= edge.c;
      matrix[index.get(edge.v)][index.get(edge.u)] -= edge.c;
    }
  }
  for (let i = 0; i < count; i++) {
    const left = matrix[i].reduce((sum, value, j) => sum + value * vertices[interior[j]].y, 0);
    const right = edges.filter(e => (e.u === interior[i] && e.v === top) ||
      (e.v === interior[i] && e.u === top)).reduce((sum, e) => sum + e.c * board.side, 0);
    if (left !== right) throw new Error("Original layout violates Kirchhoff conservation");
  }

  const augmented = matrix.map((row, i) => [
    ...row.map(n => fraction(n)),
    ...row.map((_, j) => fraction(i === j ? 1 : 0))
  ]);
  for (let column = 0; column < count; column++) {
    const pivot = augmented[column][column];
    if (!pivot[0]) throw new Error("Singular interior conductance matrix");
    for (let j = column; j < 2 * count; j++) augmented[column][j] = div(augmented[column][j], pivot);
    for (let i = 0; i < count; i++) {
      if (i === column || !augmented[i][column][0]) continue;
      const factor = augmented[i][column];
      for (let j = column; j < 2 * count; j++) {
        augmented[i][j] = sub(augmented[i][j], mul(factor, augmented[column][j]));
      }
    }
  }
  const inverse = augmented.map(row => row.slice(count));
  const entry = (a, b) => index.has(a) && index.has(b) ? inverse[index.get(a)][index.get(b)] : zero;
  function resistance(a, b) {
    return sub(add(entry(a.v, b.v), entry(a.u, b.u)),
      add(entry(a.v, b.u), entry(a.u, b.v)));
  }

  function geometry(potential, conductance) {
    const heights = edges.map(e => sub(potential[e.v], potential[e.u]));
    if (heights.some(h => h[0] <= 0n)) return { reason: "reversed edge" };
    const widths = heights.map((height, i) => scale(div(height, fraction(2)), conductance[i]));
    const lowerPrefix = Array(edges.length);
    const upperPrefix = Array(edges.length);
    for (let v = 0; v < vertices.length; v++) {
      const incoming = edges.map((e, i) => [e, i]).filter(([e]) => e.v === v).sort((a, b) => a[0].x - b[0].x);
      const outgoing = edges.map((e, i) => [e, i]).filter(([e]) => e.u === v).sort((a, b) => a[0].x - b[0].x);
      let sumIn = zero;
      let sumOut = zero;
      for (const [, i] of incoming) { upperPrefix[i] = sumIn; sumIn = add(sumIn, widths[i]); }
      for (const [, i] of outgoing) { lowerPrefix[i] = sumOut; sumOut = add(sumOut, widths[i]); }
      if (v !== bottom && v !== top && !equal(sumIn, sumOut)) return { reason: "current mismatch" };
      if (v === bottom && !equal(sumOut, fraction(board.side))) return { reason: "nonsquare source" };
      if (v === top && !equal(sumIn, fraction(board.side))) return { reason: "nonsquare sink" };
    }
    const offsets = Array(vertices.length).fill(null);
    offsets[bottom] = zero;
    const queue = [bottom];
    for (let cursor = 0; cursor < queue.length; cursor++) {
      const v = queue[cursor];
      for (let i = 0; i < edges.length; i++) {
        const edge = edges[i];
        if (edge.u !== v && edge.v !== v) continue;
        const difference = sub(lowerPrefix[i], upperPrefix[i]);
        const other = edge.u === v ? edge.v : edge.u;
        const candidate = edge.u === v ? add(offsets[v], difference) : sub(offsets[v], difference);
        if (offsets[other] === null) { offsets[other] = candidate; queue.push(other); }
        else if (!equal(offsets[other], candidate)) return { reason: "inconsistent horizontal offsets" };
      }
    }
    if (offsets.some(x => x === null)) return { reason: "disconnected graph" };
    const rationalTiles = edges.map((edge, i) => [
      conductance[i] === 1 ? widths[i] : heights[i],
      add(offsets[edge.u], lowerPrefix[i]), potential[edge.u], widths[i], heights[i]
    ]);
    let commonDenominator = 1n;
    for (const row of rationalTiles) for (const [, denominator] of row) {
      commonDenominator = commonDenominator / gcd(commonDenominator, denominator) * denominator;
    }
    let integerTiles = rationalTiles.map(row => row.map(([n, d]) => n * (commonDenominator / d)));
    const commonFactor = integerTiles.map(row => row[0]).reduce(gcd);
    const side = BigInt(board.side) * commonDenominator / commonFactor;
    if (integerTiles.some(row => row.some(n => n % commonFactor))) return { reason: "nonintegral normalization" };
    integerTiles = integerTiles.map(row => row.map(n => n / commonFactor));
    if (integerTiles.some(row => row[0] > BigInt(maxLabel))) return { reason: "label cutoff" };
    const labels = new Set(integerTiles.map(row => row[0].toString()));
    if (labels.size !== edges.length) return { reason: "repeated labels" };
    let area = 0n;
    for (let i = 0; i < integerTiles.length; i++) {
      const [k, x, y, w, h] = integerTiles[i];
      if (!((w === k && h === 2n * k) || (h === k && w === 2n * k)) ||
          x < 0n || y < 0n || x + w > side || y + h > side) return { reason: "invalid bounds" };
      for (let j = 0; j < i; j++) {
        const [, a, b, c, d] = integerTiles[j];
        if (x < a + c && a < x + w && y < b + d && b < y + h) return { reason: "overlap" };
      }
      area += w * h;
    }
    if (area !== side * side) return { reason: "incorrect area" };
    const tiles = integerTiles.map(row => row.map(n => {
      if (n > BigInt(Number.MAX_SAFE_INTEGER)) throw new Error("Unsafe output coordinate");
      return Number(n);
    }));
    return { side: Number(side), mask: integerTiles.reduce((m, row) => m | (1n << (row[0] - 1n)), 0n).toString(16), tiles };
  }

  const originalPotential = vertices.map(v => fraction(v.y));
  const originalConductance = edges.map(e => e.c);
  const control = geometry(originalPotential, originalConductance);
  if (control.reason) throw new Error("Original graph reconstruction failed: " + control.reason);
  const divisor = board.tiles.map(t => BigInt(t[0])).reduce(gcd);
  const expected = board.tiles.map(row => row.map(n => Number(BigInt(n) / divisor)));
  if (JSON.stringify(expected) !== JSON.stringify(control.tiles)) throw new Error("Original coordinates changed");
  const rejected = {};
  const results = [];
  let pairs = 0;
  let balancedPairs = 0;
  for (let i = 0; i < edges.length; i++) {
    if (edges[i].c !== 1) continue;
    for (let j = 0; j < edges.length; j++) {
      if (edges[j].c !== 4) continue;
      pairs++;
      const a = add(fraction(1, 3), resistance(edges[i], edges[i]));
      const b = resistance(edges[i], edges[j]);
      const c = add(fraction(-1, 3), resistance(edges[j], edges[j]));
      const h = edges[i].height;
      const k = edges[j].height;
      const numerator = sub(add(scale(c, BigInt(h) * BigInt(h)), scale(a, BigInt(k) * BigInt(k))), scale(b, 2n * BigInt(h) * BigInt(k)));
      if (numerator[0]) continue;
      balancedPairs++;
      const determinant = sub(mul(a, c), mul(b, b));
      if (!determinant[0]) throw new Error("Singular conductance update");
      const alpha = div(sub(scale(c, h), scale(b, k)), determinant);
      const beta = div(sub(scale(a, k), scale(b, h)), determinant);
      const potential = vertices.map((v, vertex) => {
        const first = sub(entry(vertex, edges[i].v), entry(vertex, edges[i].u));
        const second = sub(entry(vertex, edges[j].v), entry(vertex, edges[j].u));
        return sub(fraction(v.y), add(mul(first, alpha), mul(second, beta)));
      });
      const conductance = originalConductance.slice();
      conductance[i] = 4;
      conductance[j] = 1;
      const result = geometry(potential, conductance);
      if (result.reason) rejected[result.reason] = (rejected[result.reason] ?? 0) + 1;
      else results.push({ flippedLabels: [edges[i].label, edges[j].label], ...result });
    }
  }
  return { sourceMask: board.mask, vertices: vertices.length, pairs, balancedPairs, rejected, control, results };
}

if (process.argv[1] === fileURLToPath(import.meta.url)) {
  const [file, maxLabel] = process.argv.slice(2);
  const boards = JSON.parse(fs.readFileSync(file, "utf8"));
  console.log(JSON.stringify(boards.map(board => orientationNeighbours(board, Number(maxLabel ?? 126)))));
}
