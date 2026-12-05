import {readFileSync} from "node:fs";
import {createHash} from "node:crypto";

function verifyGrid135(csv) {
  const tri = n => n * (n - 1) / 2;
  function requireThat(condition, message) {
    if (!condition) throw new Error(message);
  }

  // For t full A pairs, allocate the remaining endpoints to individual z layers.
  // Each layer with v endpoints can contribute at most min(t, floor(v*v/4)).
  const maxima = [];
  for (let t = 0; t <= 9; t++) {
    const budget = 18 - 2 * t;
    const best = Array(budget + 1).fill(0);
    for (let v = 1; v <= budget; v++) {
      best[v] = best[v - 1];
      for (let h = 2; h <= v; h++) {
        best[v] = Math.max(best[v], best[v - h] + Math.min(t, Math.floor(h * h / 4)));
      }
    }
    maxima.push(best[budget]);
  }
  requireThat(maxima.join() === "0,8,9,9,9,8,6,4,1,0", "18-anchor local bound");

  // Check the algebraic support-loss identity on two actual 18-anchor colorings.
  // Indices 0..7 represent the A pairs; 8..12 and 13..17 hold B and C.
  const cells = [];
  for (let z = 0; z < 3; z++) {
    const size = z < 2 ? 2 : 1;
    for (let i = 0; i < size; i++) for (let j = 0; j < size; j++) {
      cells.push([2 * (2 * i + j), 2 * (2 * i + j) + 1, 8 + 2 * z + i, 13 + 2 * z + j]);
    }
  }
  let gridSubsets = 0;
  for (const keep of [511, 341]) {
    const edge = Array.from({length: 18}, () => Array(18));
    let id = 0;
    for (let j = 1; j < 18; j++) for (let i = 0; i < j; i++) edge[i][j] = id++;
    const supports = [];
    for (const [index, [a, d, b, c]] of cells.entries()) {
      if (!(keep & (1 << index))) continue;
      edge[d][c] = edge[a][b];
      edge[d][b] = edge[a][c];
      supports.push((1 << a) | (1 << d) | (1 << b) | (1 << c));
    }
    const marks = new Uint32Array(id);
    for (let subset = 0; subset < (1 << 18); subset++) {
      const nodes = [];
      for (let v = 0; v < 18; v++) if (subset & (1 << v)) nodes.push(v);
      let actual = 0;
      for (let j = 1; j < nodes.length; j++) for (let i = 0; i < j; i++) {
        const color = edge[nodes[i]][nodes[j]];
        if (marks[color] === subset + 1) continue;
        marks[color] = subset + 1;
        actual++;
      }
      const full = supports.filter(s => (subset & s) === s).length;
      requireThat(actual === tri(nodes.length) - 2 * full && actual !== 133, "literal grid coloring");
      gridSubsets++;
    }
  }

  // For n=50+10q+r the capacity is 25q+floor(r*r/4). Advancing q by 1
  // adds 50 to twice the capacity and 30 to the required bound 3n-6.
  for (let n = 128; n <= 139; n++) {
    const q = Math.floor((n - 50) / 10), r = (n - 50) % 10;
    requireThat(2 * (25 * q + Math.floor(r * r / 4)) >= 3 * n - 6, "tail seed");
  }
  const attained = new Set();
  for (let n = 0; n <= 128; n++) {
    let best = 0;
    for (let a = 1; 2 * a * a <= n; a++) {
      for (let b = a; 2 * a * b <= n; b++) {
        const rem = n - 2 * a * b;
        const layers = Math.floor(rem / (a + b));
        const extra = rem % (a + b);
        for (let i = 0; i <= Math.min(extra, a); i++) {
          const j = extra - i;
          if (j <= b) best = Math.max(best, layers * a * b + i * j);
        }
      }
    }
    for (let e = 0; e <= best; e++) attained.add(tri(n) - 2 * e);
  }
  const missing = new Set();
  for (let k = 134; k <= tri(127); k++) if (!attained.has(k)) missing.add(k + 2);
  requireThat(missing.size === 931 && Math.min(...missing) === 140 && Math.max(...missing) === 6565, "finite exceptions");

  // Give literal edges and attachments actual colors. For each color, find the
  // minimum class-prefix triple at which it appears; verify this minimum occurs.
  // A 3D prefix sum then counts all colors on every class occupancy triple.
  const stats = {graphs: 0, twoClass: 0, marked: 0, edges: 0, prefixTriples: 0, maxAnchors: 0};
  const lines = csv.trimEnd().split("\n");
  requireThat(lines.shift() === "total,a,b,d,modes_base3", "CSV header");
  for (const line of lines) {
    const row = line.split(",").map(Number);
    requireThat(row.length === 5 && row.every(x => Number.isSafeInteger(x) && x >= 0), "row schema");
    const [targetTotal, a, b, d, code] = row;
    requireThat(missing.delete(targetTotal) && code < 3 ** 9, "unexpected or duplicate total");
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
    requireThat(!counts.includes(135) && counts[counts.length - 1] === targetTotal, "forbidden prefix palette");
    stats.graphs++;
    if (d === 0) stats.twoClass++; else stats.marked++;
    stats.edges += tri(n);
    stats.prefixTriples += counts.length;
    stats.maxAnchors = Math.max(stats.maxAnchors, n);
  }
  requireThat(!missing.size && stats.twoClass === 908 && stats.marked === 23, "complete finite coverage");
  return {target: 135, gridSubsets, localMaxima: maxima, ...stats};
}

const bytes = readFileSync(new URL("./witnesses.csv", import.meta.url));
if (createHash("sha256").update(bytes).digest("hex") !== "01185a7fb0bc74125764b2cca23a662df21ff1592cbba8e37a1b88bcbd8f5eef") throw Error("witness file SHA-256 mismatch");
console.log(JSON.stringify(verifyGrid135(bytes.toString("utf8")), null, 2));
