import {readFileSync} from "node:fs";
import {createHash} from "node:crypto";

function capacities(order) {
  let best = 0;
  // A full odd-prime affine plane, with each direction pair used at most twice.
  for (const prime of [3, 5, 7]) {
    const extra = order - 2 * prime * prime;
    if (extra < 0) continue;
    const layers = Math.min(Math.floor(extra / (2 * prime)), prime * (prime + 1));
    const left = extra - 2 * prime * layers;
    const partial = layers < prime * (prime + 1) ? Math.min(left, 2 * prime - 1) : 0;
    best = Math.max(best, prime * prime * layers + Math.floor(partial * partial / 4));
  }
  // A plain rectangle on at most two complete layers. A third partial layer
  // has at most three endpoints, so it cannot repeat a four-label rectangle.
  for (let a = 1; 2 * a * a <= order; a++) {
    for (let b = a; 2 * a * b <= order; b++) {
      const extra = order - 2 * a * b;
      const layers = Math.min(2, Math.floor(extra / (a + b)));
      const partial = Math.min(extra - (a + b) * layers, layers === 2 ? 3 : a + b - 1);
      for (let x = 0; x <= Math.min(partial, a); x++) {
        const y = partial - x;
        if (y <= b) best = Math.max(best, a * b * layers + x * y);
      }
    }
  }
  return best;
}


function localBounds() {
  const maxima = [];
  for (let t = 0; t <= 10; t++) {
    const budget = 20 - 2 * t;
    const dp = Array(budget + 1).fill(0);
    for (let v = 1; v <= budget; v++) {
      dp[v] = dp[v - 1];
      for (let h = 2; h <= v; h++) {
        dp[v] = Math.max(dp[v], dp[v - h] + Math.min(t, Math.floor(h * h / 4)));
      }
    }
    maxima.push(dp[budget]);
  }
  if (maxima.join() !== "0,9,10,10,12,10,8,7,4,1,0") throw Error("20-anchor table");
  for (let h = 1; h <= 12; h++) {
    const upper = Math.min(4, Math.floor(h * h / 4));
    if (upper > h || (upper === h) !== (h === 4)) throw Error("rectangle equality");
  }
  return maxima;
}


function affineRectangleAudit(prime) {
  const mod = x => (x % prime + prime) % prime;
  const points = Array.from({length: prime * prime}, (_, i) => [i % prime, Math.floor(i / prime)]);
  const directions = Array.from({length: prime}, (_, i) => [1, i]).concat([[0, 1]]);
  const projections = [];
  for (let u = 0; u < directions.length; u++) {
    for (let v = u + 1; v < directions.length; v++) {
      const [a, b] = directions[u], [c, d] = directions[v];
      const determinant = mod(a * d - b * c);
      let inverse = 1;
      while (mod(inverse * determinant) !== 1) inverse++;
      const coordinates = points.map(([x, y]) =>
        [mod(inverse * (d * x - c * y)), mod(inverse * (a * y - b * x))]);
      if (new Set(coordinates.map(x => x.join(","))).size !== prime * prime) {
        throw Error("noninjective field coordinates");
      }
      projections.push(coordinates);
    }
  }
  let rectangles = 0, fourSets = 0, max = 0;
  for (let a = 0; a < points.length; a++) {
    for (let b = a + 1; b < points.length; b++) {
      for (let c = b + 1; c < points.length; c++) {
        for (let d = c + 1; d < points.length; d++) {
          let count = 0;
          for (const coordinates of projections) {
            const xs = new Set([a, b, c, d].map(i => coordinates[i][0]));
            const ys = new Set([a, b, c, d].map(i => coordinates[i][1]));
            if (xs.size === 2 && ys.size === 2) count++;
          }
          if (count > 1) throw Error("rectangle has two different direction pairs");
          if (count) rectangles++;
          fourSets++;
          max = Math.max(max, count);
        }
      }
    }
  }
  return {prime, points: points.length, directions: directions.length,
    directionPairs: projections.length, fourSets, rectangles, max};
}

function testGridCandidate(cells, retained, order) {
  const edge = Array.from({length: order}, () => Array(order));
  const used = new Set();
  let nextColor = 0;
  for (let j = 1; j < order; j++) {
    for (let i = 0; i < j; i++) edge[i][j] = nextColor++;
  }
  const supports = [];
  for (const index of retained) {
    const [a, d, b, c] = cells[index];
    for (const [u, v] of [[a, b], [d, c], [a, c], [d, b]]) {
      const key = [Math.min(u, v), Math.max(u, v)].join(",");
      if (used.has(key)) throw Error("an edge has two assigned cells");
      used.add(key);
    }
    edge[Math.min(d, c)][Math.max(d, c)] = edge[Math.min(a, b)][Math.max(a, b)];
    edge[Math.min(d, b)][Math.max(d, b)] = edge[Math.min(a, c)][Math.max(a, c)];
    supports.push((1 << a) | (1 << d) | (1 << b) | (1 << c));
  }
  const stamp = new Uint32Array(nextColor);
  let maximumOn20 = 0;
  for (let subset = 0; subset < (1 << order); subset++) {
    const vertices = [];
    for (let v = 0; v < order; v++) if (subset & (1 << v)) vertices.push(v);
    let actual = 0;
    for (let j = 1; j < vertices.length; j++) {
      for (let i = 0; i < j; i++) {
        const color = edge[vertices[i]][vertices[j]];
        if (stamp[color] === subset + 1) continue;
        stamp[color] = subset + 1;
        actual++;
      }
    }
    const full = supports.filter(s => (subset & s) === s).length;
    if (actual !== vertices.length * (vertices.length - 1) / 2 - 2 * full || actual === 166) {
      throw Error("wrong induced grid palette");
    }
    if (vertices.length === 20) maximumOn20 = Math.max(maximumOn20, full);
  }
  const colors = new Set(edge.flat().filter(x => x !== undefined)).size;
  return {vertices: order, cells: retained.length, subsets: 1 << order, allColors: colors, maximumOn20};
}

function verifyAll(csv) {
  function requireThat(test, message) { if (!test) throw Error(message); }
  const tri = n => n * (n - 1) / 2;
  const maxima = localBounds();
  const rectangles = [3, 5, 7].map(affineRectangleAudit);
  const cells = [[0,1,8,10],[2,3,9,10],[4,5,8,11],[6,7,9,11],[0,1,12,14],[2,3,13,14],[4,5,12,15],[6,7,13,15],[0,1,16,18],[2,3,17,18],[6,7,16,19]];
  const gridReplay = testGridCandidate(cells, cells.map((_, i) => i), 20);
  const twiceCapacity = n => {
    const q = Math.floor((n - 50) / 10), r = (n - 50) % 10;
    return 2 * (25 * q + Math.floor(r * r / 4));
  };
  requireThat(twiceCapacity(128) >= 3 * 128 - 6, "tail base");
  for (let n = 129; n <= 257; n++) {
    requireThat(twiceCapacity(n) >= 3 * n, "additive tail base");
    requireThat(Math.ceil((n - 50) / 10) <= 30, "available directions");
  }
  const attained = new Set();
  for (let n = 0; n <= 128; n++) {
    for (let e = 0; e <= capacities(n); e++) attained.add(tri(n) - 2 * e);
  }
  const missing = new Set();
  for (let k = 167; k <= 8001; k++) if (!attained.has(k)) {
    missing.add(`167,${k + 1}`);
    missing.add(`168,${k + 2}`);
  }
  requireThat(missing.size === 2228 && missing.has("167,7506") && ![...missing].some(x => +x.split(",")[1] > 7507), "finite complement");
  // Give literal edges and attachments actual colors. For each color, find the
  // minimum class-prefix triple at which it appears; verify this minimum occurs.
  // A 3D prefix sum then counts all colors on every class occupancy triple.
  const stats = {graphs: 0, twoClass: 0, threeClass: 0, edges: 0, prefixTriples: 0, maxAnchors: 0};
  const lines = csv.trimEnd().split("\n");
  requireThat(lines.shift() === "target,total,a,b,d,modes_base3", "CSV header");
  for (const line of lines) {
    const row = line.split(",").map(Number);
    requireThat(row.length === 6 && row.every(x => Number.isSafeInteger(x) && x >= 0), "row schema");
    const [target, targetTotal, a, b, d, code] = row;
    requireThat(missing.delete(`${target},${targetTotal}`) && code < 3 ** 9, "unexpected or duplicate total");
    const sizes = [a, b, d], n = a + b + d;
    const modes = Array.from({length: 9}, (_, i) => Math.floor(code / 3 ** i) % 3);
    const colorOfRole = Array(9).fill(-1);
    const minima = [[0, 0, 0]], realized = [true];
    function add(role, x, y, z) {
      const mode = modes[role];
      if (mode === 0) return;
      let id = colorOfRole[role];
      if (mode === 2 || id === -1) {
        id = minima.length;
        minima.push([x, y, z]);
        realized.push(true);
        if (mode === 1) colorOfRole[role] = id;
      } else {
        const old = minima[id];
        const next = [Math.min(x, old[0]), Math.min(y, old[1]), Math.min(z, old[2])];
        const stillPresent = realized[id] && next.every((v, i) => old[i] === v);
        realized[id] = stillPresent || (next[0] === x && next[1] === y && next[2] === z);
        minima[id] = next;
      }
    }
    const cross = [[-1, 6, 7], [6, -1, 8], [7, 8, -1]];
    const vertices = [];
    for (let h = 0; h < 3; h++) for (let i = 1; i <= sizes[h]; i++) {
      const spoke = [0, 0, 0];
      spoke[h] = i;
      add(2 * h + 1, ...spoke);
      for (const [g, j] of vertices) {
        const thresholds = [...spoke];
        thresholds[g] = Math.max(thresholds[g], j);
        add(g === h ? 2 * h : cross[g][h], ...thresholds);
      }
      vertices.push([h, i]);
    }
    requireThat(realized.every(Boolean) && minima.length === targetTotal, "literal full palette");
    const sy = d + 1, sx = (b + 1) * sy;
    const counts = new Uint32Array((a + 1) * sx);
    for (const [x, y, z] of minima) counts[x * sx + y * sy + z]++;
    for (let x = 0; x <= a; x++) for (let y = 0; y <= b; y++) for (let z = 1; z <= d; z++) {
      const pos = x * sx + y * sy + z;
      counts[pos] += counts[pos - 1];
    }
    for (let x = 0; x <= a; x++) for (let y = 1; y <= b; y++) for (let z = 0; z <= d; z++) {
      const pos = x * sx + y * sy + z;
      counts[pos] += counts[pos - sy];
    }
    for (let x = 1; x <= a; x++) for (let y = 0; y <= b; y++) for (let z = 0; z <= d; z++) {
      const pos = x * sx + y * sy + z;
      counts[pos] += counts[pos - sx];
    }
    requireThat(!counts.includes(target) && counts[counts.length - 1] === targetTotal, "forbidden prefix palette");
    stats.graphs++;
    if (d === 0) stats.twoClass++; else stats.threeClass++;
    stats.edges += tri(n);
    stats.prefixTriples += counts.length;
    stats.maxAnchors = Math.max(stats.maxAnchors, n);
  }

  requireThat(!missing.size, "complete finite cover");
  requireThat(stats.graphs === 2228 && stats.edges === 16292069 && stats.prefixTriples === 4688717 && stats.maxAnchors === 204, "replay totals");
  return {targets: [167, 168], maxima, rectangles, gridReplay, ...stats};
}


const bytes = readFileSync(new URL("./witnesses.csv", import.meta.url));
if (createHash("sha256").update(bytes).digest("hex") !== "df98f63c0dc944200bd54727268810d442919f115cb8ddd3db7fdd4be784b305") {
  throw Error("witness file digest mismatch");
}
console.log(JSON.stringify(verifyAll(bytes.toString("utf8")), null, 2));
