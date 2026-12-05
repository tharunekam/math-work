import assert from "node:assert/strict";
import {
  createHash
} from "node:crypto";

// Finite palettes and affine geometries follow the earlier owned affine-grid
// construction. The small twenty-four-anchor improvement is documented in README.md.
function capacities(order) {
  let best = 0;
  // A full odd-prime affine plane, with each direction pair used at most twice.
  for (const prime of [3, 5, 7]) {
    const extra = order - 2 * prime * prime;
    if (extra < 0)
      continue;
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
        if (y <= b)
          best = Math.max(best, a * b * layers + x * y);
      }
    }
  }
  return best;
}

function affineRectangleAudit(prime) {
  const mod = x => (x % prime + prime) % prime;
  const points = Array.from({
    length: prime * prime
  }, (_, i) => [i % prime, Math.floor(i / prime)]);
  const directions = Array.from({
    length: prime
  }, (_, i) => [1, i]).concat([
    [0, 1]
  ]);
  const projections = [];
  for (let u = 0; u < directions.length; u++) {
    for (let v = u + 1; v < directions.length; v++) {
      const [a, b] = directions[u], [c, d] = directions[v];
      const determinant = mod(a * d - b * c);
      let inverse = 1;
      while (mod(inverse * determinant) !== 1)
        inverse++;
      const coordinates = points.map(([x, y]) => [
        mod(inverse * (d * x - c * y)),
        mod(inverse * (a * y - b * x))
      ]);
      if (new Set(coordinates.map(x => x.join(","))).size !== prime * prime) {
        throw Error("noninjective field coordinates");
      }
      projections.push(coordinates);
    }
  }
  let rectangles = 0,
    fourSets = 0,
    max = 0;
  for (let a = 0; a < points.length; a++) {
    for (let b = a + 1; b < points.length; b++) {
      for (let c = b + 1; c < points.length; c++) {
        for (let d = c + 1; d < points.length; d++) {
          let count = 0;
          for (const coordinates of projections) {
            const xs = new Set([a, b, c, d].map(i => coordinates[i][0]));
            const ys = new Set([a, b, c, d].map(i => coordinates[i][1]));
            if (xs.size === 2 && ys.size === 2)
              count++;
          }
          if (count > 1)
            throw Error("rectangle has two different direction pairs");
          if (count)
            rectangles++;
          fourSets++;
          max = Math.max(max, count);
        }
      }
    }
  }
  return {
    prime,
    points: points.length,
    directions: directions.length,
    directionPairs: projections.length,
    fourSets,
    rectangles,
    max
  };
}

function homogeneousTwo(target, totals, bound = 256) {
  const open = new Set(totals),
    out = [];
  const triangle = x => x * (x - 1) / 2;
  const role = (mode, count) => mode === 2 ? count : mode === 1 && count > 0 ? 1 : 0;
  const positions = [0, 1, 2, 3, 6];
  for (let code = 0; code < 243 && open.size; code++) {
    let z = code;
    const modes = [];
    for (let i = 0; i < 5; i++) {
      modes.push(z % 3);
      z = Math.floor(z / 3);
    }
    const first = Array.from({
      length: bound + 1
    }, (_, a) => role(modes[0], triangle(a)) + role(modes[1], a));
    const second = Array.from({
      length: bound + 1
    }, (_, b) => role(modes[2], triangle(b)) + role(modes[3], b));
    // A forbidden prefix remains present when either class is enlarged.
    let largestB = bound;
    for (let a = 0; a <= bound && largestB >= 0 && open.size; a++) {
      for (let b = 0; b <= largestB; b++) {
        const c = 1 + first[a] + second[b] + role(modes[4], a * b);
        if (c === target) {
          largestB = b - 1;
          break;
        }
        if (c > target && open.has(c)) {
          const fullCode = modes.reduce((sum, m, i) => sum + m * 3 ** positions[i], 0);
          out.push([target, c, a, b, 0, fullCode]);
          open.delete(c);
        }
      }
    }
  }
  return {
    rows: out,
    remaining: [...open].sort((a, b) => a - b)
  };
}

function homogeneousFixedThird(target, totals, d, bound = 256) {
  const open = new Set(totals),
    out = [];
  const role = (mode, count) => mode === 2 ? count : mode === 1 && count > 0 ? 1 : 0;
  const tri = x => x * (x - 1) / 2;
  const positions = d === 1 ? [0, 1, 2, 3, 5, 6, 7, 8] : [0, 1, 2, 3, 4, 5, 6, 7, 8];
  const modeCount = 3 ** positions.length;
  let checked = 0;
  for (let modeCode = 0; modeCode < modeCount && open.size; modeCode++) {
    const modes = Array(9).fill(0);
    let v = modeCode;
    for (const p of positions) {
      modes[p] = v % 3;
      v = Math.floor(v / 3);
    }
    const U = modes[2] === 2 ? 1 : 0;

    // For b >= 2, the palette equation is linear or quadratic in b.
    // The smaller occupancies are checked separately for shared-role activation.
    function firstB(a, z, total) {
      const base = 1
        + role(modes[0], tri(a))
        + role(modes[1], a)
        + role(modes[4], tri(z))
        + role(modes[5], z)
        + role(modes[7], a * z);
      if (base === total)
        return 0;
      const one = base + role(modes[3], 1) + role(modes[6], a) + role(modes[8], z);
      if (one === total)
        return 1;
      const constant = base
        + (modes[2] === 1 ? 1 : 0)
        + (modes[3] === 1 ? 1 : 0)
        + (modes[6] === 1 && a > 0 ? 1 : 0)
        + (modes[8] === 1 && z > 0 ? 1 : 0);
      const V = (modes[3] === 2 ? 1 : 0) + (modes[6] === 2 ? a : 0) + (modes[8] === 2 ? z : 0);
      if (!U) {
        if (!V)
          return constant === total ? 2 : Infinity;
        const b = (total - constant) / V;
        return Number.isInteger(b) && b >= 2 ? b : Infinity;
      }
      const disc = (2 * V - 1) ** 2 + 8 * (total - constant);
      if (disc < 0)
        return Infinity;
      const root = Math.sqrt(disc);
      if (!Number.isInteger(root))
        return Infinity;
      const b = (root - (2 * V - 1)) / 2;
      return Number.isInteger(b) && b >= 2 ? b : Infinity;
    }
    // A forbidden prefix remains present when either class is enlarged.
    let largestB = bound;
    for (let a = 0; a <= bound && largestB >= 0 && open.size; a++) {
      for (let z = 0; z <= d; z++)
        largestB = Math.min(largestB, firstB(a, z, target) - 1);
      if (largestB < 0)
        break;
      for (const c of open) {
        const b = firstB(a, d, c);
        checked++;
        if (b <= largestB) {
          const fullCode = modes.reduce((s, x, i) => s + x * 3 ** i, 0);
          out.push([target, c, a, b, d, fullCode]);
          open.delete(c);
        }
      }
    }
  }
  return {
    rows: out,
    remaining: [...open].sort((a, b) => a - b),
    checked
  };
}

// Find the least class prefix containing each literal color.
function literalReplay(rows, requiredTotals) {
  let totalEdges = 0,
    totalPalettes = 0,
    maxAnchors = 0;
  const demanded = new Set(requiredTotals);
  for (const row of rows) {
    const [target, c, a, b, d, code] = row,
      sizes = [a, b, d],
      n = a + b + d;
    if (target !== 246 || !demanded.delete(c))
      throw Error("unexpected pair");
    const modes = Array.from({
        length: 9
      }, (_, i) => Math.floor(code / 3 ** i) % 3),
      roles = Array(9).fill(-1);
    const minima = [
        [0, 0, 0]
      ],
      actual = [true];
    const add = (role, x, y, z) => {
      const mode = modes[role];
      if (!mode)
        return;
      let id = roles[role];
      if (mode === 2 || id < 0) {
        id = minima.length;
        minima.push([x, y, z]);
        actual.push(true);
        if (mode === 1)
          roles[role] = id;
      } else {
        const old = minima[id],
          next = [Math.min(x, old[0]), Math.min(y, old[1]), Math.min(z, old[2])];
        actual[id] =
          (actual[id] && next.every((t, i) => t === old[i])) ||
          (next[0] === x && next[1] === y && next[2] === z);
        minima[id] = next;
      }
    };
    const vertices = [],
      cross = [
        [-1, 6, 7],
        [6, -1, 8],
        [7, 8, -1]
      ];
    for (let cls = 0; cls < 3; cls++)
      for (let index = 1; index <= sizes[cls]; index++) {
        const endpoint = [0, 0, 0];
        endpoint[cls] = index;
        add(2 * cls + 1, ...endpoint);
        for (const [other, oldIndex] of vertices) {
          const threshold = [...endpoint];
          threshold[other] = Math.max(threshold[other], oldIndex);
          add(other === cls ? 2 * cls : cross[other][cls], ...threshold);
        }
        vertices.push([cls, index]);
      }
    if (!actual.every(Boolean) || minima.length !== c)
      throw Error("literal full color mismatch " + row);
    const sy = d + 1,
      sx = (b + 1) * sy,
      counts = new Uint32Array((a + 1) * sx);
    // Three prefix sums count the colors visible at every class occupancy.
    for (const [x, y, z] of minima)
      counts[x * sx + y * sy + z]++;
    for (let x = 0; x <= a; x++)
      for (let y = 0; y <= b; y++)
        for (let z = 1; z <= d; z++)
          counts[x * sx + y * sy + z] += counts[x * sx + y * sy + z - 1];
    for (let x = 0; x <= a; x++)
      for (let y = 1; y <= b; y++)
        for (let z = 0; z <= d; z++)
          counts[x * sx + y * sy + z] += counts[x * sx + (y - 1) * sy + z];
    for (let x = 1; x <= a; x++)
      for (let y = 0; y <= b; y++)
        for (let z = 0; z <= d; z++)
          counts[x * sx + y * sy + z] += counts[(x - 1) * sx + y * sy + z];
    if (counts.includes(target) || counts.at(-1) !== c)
      throw Error("forbidden palette " + row);
    totalEdges += n * (n - 1) / 2;
    totalPalettes += counts.length;
    maxAnchors = Math.max(maxAnchors, n);
  }
  if (demanded.size)
    throw Error("missing pairs");
  return {
    graphs: rows.length,
    totalEdges,
    totalPalettes,
    maxAnchors
  };
}

function refinedTable(order) {
  const values = [];
  for (let t = 0; t <= Math.floor(order / 2); t++) {
    const h = order - 2 * t;
    if (t === 4) {
      let bound = 0;
      for (let r = 0; r <= Math.min(2, Math.floor(h / 4)); r++)
        bound = Math.max(bound, 4 * r + Math.floor(4 * (h - 4 * r) / 5));
      values.push(bound);
      continue;
    }
    const dp = Array(h + 1).fill(0);
    for (let v = 1; v <= h; v++) {
      dp[v] = dp[v - 1];
      for (let w = 2; w <= v; w++)
        dp[v] = Math.max(dp[v], dp[v - w] + Math.min(t, Math.floor(w * w / 4)));
    }
    values.push(dp[h]);
  }
  return values;
}

export function verify246() {
  const refined = refinedTable(24);
  assert.deepEqual(refined, [0, 11, 13, 13, 14, 14, 13, 12, 9, 9, 4, 1, 0]);
  // Independent finite check of the non-rectangle endpoint ratio.
  for (let b = 0; b <= 16; b++)
    for (let c = 0; c <= 16 - b; c++) {
      const h = b + c;
      const nonrectangle = Math.min(4, b * c, (b === 2 && c === 2) ? 3 : 4);
      assert.ok(nonrectangle <= Math.floor(4 * h / 5));
    }
  const rectangles = [3, 5, 7].map(affineRectangleAudit);
  const twiceCapacity = n => {
    const q = Math.floor((n - 50) / 10),
      r = (n - 50) % 10;
    return 2 * (25 * q + Math.floor(r * r / 4));
  };
  assert.ok(twiceCapacity(128) >= 3 * 128 - 6);
  for (let n = 129; n <= 257; n++) {
    assert.ok(twiceCapacity(n) >= 3 * n);
    assert.ok(Math.ceil((n - 50) / 10) <= 30);
  }
  const attained = new Uint8Array(8002);
  for (let n = 0; n <= 128; n++)
    for (let e = 0; e <= capacities(n); e++) {
      const k = n * (n - 1) / 2 - 2 * e;
      if (k >= 0 && k <= 8001)
        attained[k] = 1;
    }
  const requiredTotals = [];
  for (let k = 245; k <= 8001; k++)
    if (!attained[k])
      requiredTotals.push(k + 2);
  assert.equal(requiredTotals.length, 1079);
  assert.equal(requiredTotals.at(-1), 7507);
  const two = homogeneousTwo(246, requiredTotals, 256);
  assert.equal(two.rows.length, 1059);
  const marker = homogeneousFixedThird(246, two.remaining, 1, 256);
  assert.equal(marker.rows.length, 20);
  assert.deepEqual(marker.remaining, []);
  const rows = [...two.rows, ...marker.rows].sort((a, b) => a[1] - b[1]);
  const replay = literalReplay(rows, requiredTotals);
  assert.deepEqual(replay, {
    graphs: 1079,
    totalEdges: 4134168,
    totalPalettes: 1115606,
    maxAnchors: 250
  });
  return {
    status: "MATHEMATICAL_AND_LITERAL_CHECKS_COMPLETE",
    nativeLean: "pending",
    target: 246,
    internalForbidden: 244,
    refined,
    rectangles,
    ...replay,
    twoClass: 1059,
    singletonMarker: 20,
    rowsSha256: createHash("sha256").update(JSON.stringify(rows)).digest("hex")
  };
}

export {
  capacities,
  affineRectangleAudit,
  homogeneousTwo,
  homogeneousFixedThird,
  refinedTable
};

if (import.meta.url === new URL(process.argv[1], "file:").href)
  console.log(JSON.stringify(verify246(), null, 2));
