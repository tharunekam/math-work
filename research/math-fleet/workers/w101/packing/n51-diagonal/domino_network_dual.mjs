import { fileURLToPath } from "node:url";
import fs from "node:fs";

export function orientationNeighbours(board, maxLabel = 126, maxFlips = 2, squareOnly = true, completeMonotone = false, contractZeroEdges = false) {
  const outerWidth = board.side ?? board.w;
  const outerHeight = board.side ?? board.h;
  const originalIsSquare = outerWidth === outerHeight;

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
  const bottom = vertexAt(0, 0, outerWidth);
  const top = vertexAt(outerHeight, 0, outerWidth);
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
      (e.v === interior[i] && e.u === top)).reduce((sum, e) => sum + e.c * outerHeight, 0);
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

  // Interior vertical segments meeting only at a four-way junction are
  // distinct dual vertices. The two outer vertical sides remain single vertices.
  const verticalLevels = new Map();
  for (const [, x, y, width, height] of board.tiles) {
    for (const side of [x, x + width]) {
      if (!verticalLevels.has(side)) verticalLevels.set(side, []);
      verticalLevels.get(side).push([y, y + height]);
    }
  }
  const dualVertices = [];
  for (const [x, intervals] of [...verticalLevels].sort((a, b) => a[0] - b[0])) {
    intervals.sort((a, b) => a[0] - b[0] || a[1] - b[1]);
    let segment = null;
    for (const [bottom, top] of intervals) {
      const outerSide = x === 0 || x === outerWidth;
      if (segment && (bottom < segment.top || (outerSide && bottom === segment.top))) {
        segment.top = Math.max(segment.top, top);
      } else {
        segment = { x, bottom, top };
        dualVertices.push(segment);
      }
    }
  }
  function dualVertexAt(x, bottom, top) {
    const i = dualVertices.findIndex(v =>
      v.x === x && v.bottom <= bottom && top <= v.top);
    if (i < 0) throw new Error("Missing vertical boundary segment");
    return i;
  }
  const leftBoundary = dualVertexAt(0, 0, outerHeight);
  const rightBoundary = dualVertexAt(outerWidth, 0, outerHeight);
  for (const edge of edges) {
    edge.left = dualVertexAt(edge.x, edge.y, edge.y + edge.height);
    edge.right = dualVertexAt(edge.x + edge.width, edge.y, edge.y + edge.height);
  }

  function geometry(potential, conductance, requireSquare = squareOnly, applyLabelBound = true, requireDistinctLabels = true) {
    const signedHeights = edges.map(e => sub(potential[e.v], potential[e.u]));
    if (!contractZeroEdges && signedHeights.some(h => h[0] === 0n)) return { reason: "zero edge" };
    const signedWidths = signedHeights.map((height, i) =>
      scale(div(height, fraction(2)), conductance[i]));
    const dualPotential = Array(dualVertices.length).fill(null);
    dualPotential[leftBoundary] = zero;
    const queue = [leftBoundary];
    for (let cursor = 0; cursor < queue.length; cursor++) {
      const vertex = queue[cursor];
      for (let i = 0; i < edges.length; i++) {
        const edge = edges[i];
        if (edge.left !== vertex && edge.right !== vertex) continue;
        const other = edge.left === vertex ? edge.right : edge.left;
        const candidate = edge.left === vertex
          ? add(dualPotential[vertex], signedWidths[i])
          : sub(dualPotential[vertex], signedWidths[i]);
        if (dualPotential[other] === null) {
          dualPotential[other] = candidate;
          queue.push(other);
        } else if (!equal(dualPotential[other], candidate)) {
          return { reason: "inconsistent dual currents" };
        }
      }
    }
    if (dualPotential.some(x => x === null)) return { reason: "disconnected dual graph" };
    const outerWidth = dualPotential[rightBoundary];
    if (outerWidth[0] <= 0n) return { reason: "nonpositive outer width" };
    if (requireSquare && !equal(outerWidth, fraction(outerHeight))) {
      return { reason: "nonsquare source" };
    }
    function absolute(value) {
      return value[0] < 0n ? [-value[0], value[1]] : value;
    }
    function minimum(a, b) {
      return a[0] * b[1] <= b[0] * a[1] ? a : b;
    }
    const rationalTiles = edges.map((edge, i) => {
      const width = absolute(signedWidths[i]);
      const height = absolute(signedHeights[i]);
      return [
        conductance[i] === 1 ? width : height,
        minimum(dualPotential[edge.left], dualPotential[edge.right]),
        minimum(potential[edge.u], potential[edge.v]),
        width, height
      ];
    }).filter(row => row[0][0] !== 0n);
    let commonDenominator = outerWidth[1];
    for (const row of rationalTiles) for (const [, denominator] of row) {
      commonDenominator = commonDenominator / gcd(commonDenominator, denominator) * denominator;
    }
    let integerTiles = rationalTiles.map(row => row.map(([n, d]) => n * (commonDenominator / d)));
    const commonFactor = integerTiles.map(row => row[0]).reduce(gcd);
    const side = BigInt(outerHeight) * commonDenominator / commonFactor;
    const boxWidth = outerWidth[0] * (commonDenominator / outerWidth[1]);
    if (boxWidth % commonFactor) return { reason: "nonintegral outer width" };
    const normalizedWidth = boxWidth / commonFactor;
    if (integerTiles.some(row => row.some(n => n % commonFactor))) return { reason: "nonintegral normalization" };
    integerTiles = integerTiles.map(row => row.map(n => n / commonFactor));
    if (applyLabelBound && integerTiles.some(row => row[0] > BigInt(maxLabel))) return { reason: "label cutoff" };
    const labels = new Set(integerTiles.map(row => row[0].toString()));
    if (requireDistinctLabels && labels.size !== integerTiles.length) return { reason: "repeated labels" };
    let area = 0n;
    for (let i = 0; i < integerTiles.length; i++) {
      const [k, x, y, w, h] = integerTiles[i];
      if (!((w === k && h === 2n * k) || (h === k && w === 2n * k)) ||
          x < 0n || y < 0n || x + w > normalizedWidth || y + h > side) return { reason: "invalid bounds" };
      for (let j = 0; j < i; j++) {
        const [, a, b, c, d] = integerTiles[j];
        if (x < a + c && a < x + w && y < b + d && b < y + h) return { reason: "overlap" };
      }
      area += w * h;
    }
    if (area !== normalizedWidth * side) return { reason: "incorrect area" };
    const tiles = integerTiles.map(row => row.map(n => {
      if (n > BigInt(Number.MAX_SAFE_INTEGER)) throw new Error("Unsafe output coordinate");
      return Number(n);
    }));
    const mask = integerTiles.reduce((m, row) => m | (1n << (row[0] - 1n)), 0n).toString(16);
    const contractedEdges = signedHeights.flatMap((h, i) => h[0] === 0n ? [i] : []);
    return requireSquare ? { side: Number(side), mask, tiles, contractedEdges }
      : { w: Number(normalizedWidth), h: Number(side), mask, tiles, contractedEdges };
  }

  const originalPotential = vertices.map(v => fraction(v.y));
  const originalConductance = edges.map(e => e.c);
  const control = geometry(originalPotential, originalConductance, squareOnly && originalIsSquare, false, false);
  if (control.reason) throw new Error("Original graph reconstruction failed: " + control.reason);
  const divisor = board.tiles.map(t => BigInt(t[0])).reduce(gcd);
  const expected = board.tiles.map(row => row.map(n => Number(BigInt(n) / divisor)));
  if (JSON.stringify(expected) !== JSON.stringify(control.tiles)) throw new Error("Original coordinates changed");
  let denominator = 1n;
  for (const row of inverse) for (const [, d] of row) {
    denominator = denominator / gcd(denominator, d) * d;
  }
  const effective = edges.map(a => edges.map(b => {
    const [n, d] = resistance(a, b);
    return n * (denominator / d);
  }));

  function determinant(matrix) {
    const a = matrix.map(row => row.slice());
    let previous = 1n;
    let sign = 1n;
    for (let column = 0; column < a.length - 1; column++) {
      if (!a[column][column]) {
        const pivotRow = a.findIndex((row, index) => index > column && row[column] !== 0n);
        if (pivotRow < 0) return 0n;
        [a[column], a[pivotRow]] = [a[pivotRow], a[column]];
        sign = -sign;
      }
      const pivot = a[column][column];
      for (let i = column + 1; i < a.length; i++) {
        for (let j = column + 1; j < a.length; j++) {
          const numerator = a[i][j] * pivot - a[i][column] * a[column][j];
          if (numerator % previous) throw new Error("Nonintegral fraction-free elimination");
          a[i][j] = numerator / previous;
        }
      }
      for (let i = column + 1; i < a.length; i++) a[i][column] = 0n;
      previous = pivot;
    }
    return sign * a.at(-1).at(-1);
  }

  const dirichletIndex = new Map([...interior, top].map((v, i) => [v, i]));
  const dirichlet = Array.from({ length: count + 1 }, () => Array(count + 1).fill(0n));
  function changeConductance(target, edge, change) {
    for (const vertex of [edge.u, edge.v]) {
      if (dirichletIndex.has(vertex)) {
        const i = dirichletIndex.get(vertex);
        target[i][i] += change;
      }
    }
    if (dirichletIndex.has(edge.u) && dirichletIndex.has(edge.v)) {
      const i = dirichletIndex.get(edge.u);
      const j = dirichletIndex.get(edge.v);
      target[i][j] -= change;
      target[j][i] -= change;
    }
  }
  for (const edge of edges) changeConductance(dirichlet, edge, BigInt(edge.c));
  dirichlet[count][count] -= 2n;
  if (originalIsSquare && determinant(dirichlet) !== 0n) {
    throw new Error("Original square conductance changed");
  }

  const rejected = {};
  const results = [];
  const tests = {};
  const balanced = {};
  function testUpdate(selected) {
    const size = selected.length;
    if (squareOnly && originalIsSquare && selected.every(i => edges[i].c === edges[selected[0]].c)) return;
    tests[size] = (tests[size] ?? 0) + 1;
    let a;
    const voltage = selected.map(i => BigInt(edges[i].height));
    let square;
    if (squareOnly && size > count) {
      const changed = dirichlet.map(row => row.slice());
      for (const i of selected) {
        changeConductance(changed, edges[i], edges[i].c === 1 ? 3n : -3n);
      }
      square = determinant(changed) === 0n;
      if (!square) return;
    }
    a = selected.map((i, row) => selected.map((j, column) =>
      3n * effective[i][j] + (row === column ? (edges[i].c === 1 ? denominator : -denominator) : 0n)));
    if (square === undefined) {
      const augmented = a.map((row, i) => [...row, voltage[i]]);
      augmented.push([...voltage.map(v => 3n * denominator * v),
        2n * BigInt(outerHeight) * BigInt(outerHeight - outerWidth)]);
      square = determinant(augmented) === 0n;
    }
    if (squareOnly && !square) return;
    if (square) balanced[size] = (balanced[size] ?? 0) + 1;
    const divisor = determinant(a);
    if (!divisor) throw new Error("Singular conductance update");
    const coefficients = selected.map((_, column) => {
      const replaced = a.map((row, i) => row.map((entry, j) => j === column ? voltage[i] : entry));
      return fraction(3n * denominator * determinant(replaced), divisor);
    });
    const potential = vertices.map((v, vertex) => {
      let change = zero;
      for (let j = 0; j < selected.length; j++) {
        const edge = edges[selected[j]];
        const transfer = sub(entry(vertex, edge.v), entry(vertex, edge.u));
        change = add(change, mul(transfer, coefficients[j]));
      }
      return sub(fraction(v.y), change);
    });
    const conductance = originalConductance.slice();
    for (const i of selected) conductance[i] = 5 - conductance[i];
    const result = geometry(potential, conductance);
    if (result.reason) rejected[result.reason] = (rejected[result.reason] ?? 0) + 1;
    else results.push({ flippedEdges: selected.slice(), flippedLabels: selected.map(i => edges[i].label), ...result });
  }
  function choose(start, remaining, selected) {
    if (!remaining) { testUpdate(selected); return; }
    for (let i = start; i <= edges.length - remaining; i++) {
      selected.push(i);
      choose(i + 1, remaining - 1, selected);
      selected.pop();
    }
  }
  let enumeration = null;
  if (completeMonotone) {
    if (!squareOnly || maxFlips < edges.length) {
      throw new Error("Complete monotone search requires square targets and all flips allowed");
    }
    if (edges.length > 50) throw new Error("Enumeration counter exceeds its exact integer range");
    // The interior Laplacian is positive definite for every choice of positive
    // conductances. Its Schur complement is the effective doubled conductance
    // minus 2, so the full determinant has exactly that difference's sign.
    // Rayleigh monotonicity bounds every unfinished orientation assignment
    // between the all-1 lower completion and the all-4 upper completion.
    const order = edges.map((_, i) => i).sort((i, j) => edges[j].height - edges[i].height);
    const lower = dirichlet.map(row => row.slice());
    const upper = dirichlet.map(row => row.slice());
    for (const edge of edges) {
      if (edge.c === 4) changeConductance(lower, edge, -3n);
      else changeConductance(upper, edge, 3n);
    }
    enumeration = { nodes: 0, lowerPrunes: 0, upperPrunes: 0, leaves: 0,
      modularPrunes: 0, determinantMod3: Number((determinant(lower) % 3n + 3n) % 3n), covered: 0 };
    function visit(depth, selected) {
      enumeration.nodes++;
      const lowerSign = determinant(lower);
      if (lowerSign > 0n) {
        enumeration.lowerPrunes++;
        enumeration.covered += 2 ** (edges.length - depth);
        return;
      }
      if (depth === edges.length) {
        enumeration.leaves++;
        enumeration.covered++;
        if (lowerSign === 0n) testUpdate(selected);
        return;
      }
      if (determinant(upper) < 0n) {
        enumeration.upperPrunes++;
        enumeration.covered += 2 ** (edges.length - depth);
        return;
      }
      const index = order[depth];
      const edge = edges[index];
      changeConductance(upper, edge, -3n);
      if (edge.c === 4) selected.push(index);
      visit(depth + 1, selected);
      if (edge.c === 4) selected.pop();
      changeConductance(upper, edge, 3n);
      changeConductance(lower, edge, 3n);
      if (edge.c === 1) selected.push(index);
      visit(depth + 1, selected);
      if (edge.c === 1) selected.pop();
      changeConductance(lower, edge, -3n);
    }
    // Every allowed conductance is 1 modulo 3, so every completed grounded
    // matrix has the same determinant modulo 3.
    if (enumeration.determinantMod3 !== 0) {
      enumeration.modularPrunes++;
      enumeration.covered = 2 ** edges.length;
    } else {
      visit(0, []);
    }
    if (enumeration.covered !== 2 ** edges.length) throw new Error("Incomplete orientation partition");
  } else {
    for (let size = squareOnly && originalIsSquare ? 2 : 1; size <= maxFlips; size++) choose(0, size, []);
  }
  return { sourceMask: board.mask, vertices: vertices.length, enumeration,
    pairs: tests[2] ?? 0, balancedPairs: balanced[2] ?? 0,
    tests, balanced, rejected, control, results };
}

if (process.argv[1] === fileURLToPath(import.meta.url)) {
  const [file, maxLabel, maxFlips, mode] = process.argv.slice(2);
  const data = JSON.parse(fs.readFileSync(file, "utf8"));
  const boards = data.seeds ?? data.result?.boards ?? data;
  console.log(JSON.stringify(boards.map(board => orientationNeighbours(board, Number(maxLabel ?? 126), Number(maxFlips ?? 2), mode !== 'rectangles', mode?.startsWith('monotone'), mode === 'monotone-contract'))));
}
