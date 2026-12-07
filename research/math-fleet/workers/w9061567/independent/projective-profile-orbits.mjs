import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { createHash } from "node:crypto";

/*
 * Run with node projective-profile-orbits.mjs. The default input is a frozen copy of
 * planar-profiles.json from worker commit e4015fec5e017554a8b90a0c9b0ad07242afc29e.
 * With --span-six the program checks the two additional fixtures in commit
 * 238d9092164af8c1f602abc6df3b6386d24b824d solely for profile 1144.
 *
 * A projective view with pairwise distinct abscissae has a vertical point at
 * infinity Q. It lies on none of the 120 lines through pairs of input points.
 * All signs [Pi,Pj,Q] are constant in each cell of this line arrangement.
 * A finite representative exists even when Q itself was originally at infinity.
 *
 * For each Q, one chooses a line at infinity through Q. The sixteen rays QPi
 * give the possible cuts of its projective pencil. Crossing a ray cyclically
 * moves its point to the far end of the x order and flips that point's homogeneous
 * denominator sign. Reversing the order and reflecting y account for the two
 * possible coordinate directions. All cell and triple signs use exact integers.
 */

const size = 16;
const points = Array.from({ length: size }, (_, i) => i);
const spanSix = process.argv.slice(2).join(" ") === "--span-six";
assert(process.argv.length === 2 || (process.argv.length === 3 && spanSix));
const targets = new Set(spanSix ? [1144] : [644, 653, 1144]);
const pins = [
  [6, 7, 8, 1], [7, 8, 9, 1],
  [5, 6, 7, -1], [8, 9, 10, -1], [2, 3, 4, -1], [11, 12, 13, 1],
  [7, 8, 10, -1], [4, 5, 6, 1],
];

function cross(a, b) {
  return [
    a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2],
    a[0] * b[1] - a[1] * b[0],
  ];
}

function dot(a, b) {
  return a[0] * b[0] + a[1] * b[1] + a[2] * b[2];
}

function gcd(a, b) {
  a = a < 0n ? -a : a;
  b = b < 0n ? -b : b;
  while (b) [a, b] = [b, a % b];
  return a;
}

function configuration(data) {
  const input = points.map(i => [BigInt(data.x[i]), BigInt(data.y[i]), 1n]);
  const lines = [];
  const signs = new Int8Array(size ** 3);
  for (let a = 0; a < size; a++) {
    for (let b = a + 1; b < size; b++) {
      const line = cross(input[a], input[b]);
      const at = input.map(p => dot(line, p));
      lines.push({ a, b, at });
      for (let c = b + 1; c < size; c++) {
        assert.notEqual(at[c], 0n);
        const value = at[c] > 0n ? 1 : -1;
        for (const [i, j, k, parity] of [
          [a,b,c,1], [b,c,a,1], [c,a,b,1],
          [b,a,c,-1], [a,c,b,-1], [c,b,a,-1],
        ]) signs[(i * size + j) * size + k] = parity * value;
      }
    }
  }
  return { signs, lines };
}

// Every two-dimensional cell borders an open interval on a pair line.
// Parameterize that line by P_a + t (P_b - P_a). Its intersections with all
// others have rational t. A mediant selects an interior point of each interval.
// The two infinitesimal sides have identical other line signs.
function visitCells(lines, visit) {
  const seen = new Set();
  const side = new Int8Array(size * size);
  for (const [lineIndex, line] of lines.entries()) {
    const cuts = new Map();
    for (const other of lines) {
      const initial = other.at[line.a];
      let denominator = other.at[line.b] - initial;
      if (!denominator) continue;
      let numerator = -initial;
      if (denominator < 0n) {
        denominator = -denominator;
        numerator = -numerator;
      }
      const factor = gcd(numerator, denominator);
      numerator /= factor;
      denominator /= factor;
      cuts.set(numerator + "/" + denominator, [numerator, denominator]);
    }
    const ordered = [...cuts.values()].sort(([a,b], [c,d]) => {
      const difference = a * d - b * c;
      return difference < 0n ? -1 : difference > 0n ? 1 : 0;
    });
    for (let i = 0; i <= ordered.length; i++) {
      const left = ordered[i - 1], right = ordered[i];
      let u, v;
      if (!left) [u, v] = [right[0] - right[1], right[1]];
      else if (!right) [u, v] = [left[0] + left[1], left[1]];
      else [u, v] = [left[0] + right[0], left[1] + right[1]];
      let signature = 0n;
      for (const [j, other] of lines.entries()) {
        if (lineIndex === j) continue;
        const d = v * other.at[line.a] + u * (other.at[line.b] - other.at[line.a]);
        assert.notEqual(d, 0n);
        const sign = d > 0n ? 1 : -1;
        side[other.a * size + other.b] = sign;
        side[other.b * size + other.a] = -sign;
        if (sign > 0) signature |= 1n << BigInt(j);
      }
      for (const sign of [-1, 1]) {
        const key = sign === 1 ? signature | (1n << BigInt(lineIndex)) : signature;
        if (seen.has(key)) continue;
        seen.add(key);
        side[line.a * size + line.b] = sign;
        side[line.b * size + line.a] = -sign;
        visit(side);
      }
    }
  }
  return seen.size;
}

// For each starting point, find the longest cup and cap with each last edge.
// In the ordered plane, strictly monotone successive slopes remain strictly
// monotone after removing internal vertices. Thus the endpoint lengths decide
// existence of the required exact-size chains. Profile codes are 100*span+type.
function singleton(sign) {
  let option = 0, hasFalseFive = false;
  for (let a = 0; a < size; a++) {
    const cap = new Uint8Array(size * size), cup = new Uint8Array(size * size);
    const maxCap = new Uint8Array(size), maxCup = new Uint8Array(size);
    for (let k = a + 1; k < size; k++) {
      cap[a * size + k] = cup[a * size + k] = 2;
      maxCap[k] = maxCup[k] = 2;
    }
    for (let j = a + 1; j < size; j++) {
      for (let k = j + 1; k < size; k++) {
        const e = j * size + k;
        for (let i = a; i < j; i++) {
          const dp = sign(i, j, k) > 0 ? cup : cap;
          const previous = dp[i * size + j];
          if (previous) dp[e] = Math.max(dp[e], previous + 1);
        }
        if (cup[e] >= 5 || cap[e] >= 6) return 0;
        maxCap[k] = Math.max(maxCap[k], cap[e]);
        maxCup[k] = Math.max(maxCup[k], cup[e]);
      }
    }
    for (let k = a + 1; k < size; k++) {
      if (maxCap[k] >= 5) hasFalseFive = true;
      for (const [capSize, cupSize, mode] of [[4,4,44], [5,3,53]]) {
        if (maxCap[k] < capSize || maxCup[k] < cupSize) continue;
        const next = 100 * (k - a) + mode;
        if (option && option !== next) return 0;
        option = next;
      }
    }
  }
  return hasFalseFive ? option : 0;
}

function inspect(data) {
  const { signs, lines } = configuration(data);
  const expected = 100 * data.span + data.mode;
  assert.equal(singleton((i,j,k) => signs[(i * size + j) * size + k]), expected);
  let views = 0, allPins = 0;
  const missingHits = {};
  const cells = visitCells(lines, side => {
    const chart = Int8Array.from(points, i => i === 0 ? 1 : side[i]);
    const order = points.slice().sort((i,j) => -side[i * size + j] * chart[i] * chart[j]);
    for (let cut = 0; cut < size; cut++) {
      for (const reverse of [false, true]) {
        views++;
        const indices = reverse ? order.slice().reverse() : order;
        const orientation = (i,j,k) => {
          const a = indices[i], b = indices[j], c = indices[k];
          return signs[(a * size + b) * size + c] * chart[a] * chart[b] * chart[c];
        };
        // The first positive pin selects precisely one of the two y directions.
        const polarity = orientation(6, 7, 8);
        const sign = (i,j,k) => polarity * orientation(i,j,k);
        if (!pins.every(([a,b,c,s]) => sign(a,b,c) === s)) continue;
        allPins++;
        const code = singleton(sign);
        if (targets.has(code)) missingHits[code] = (missingHits[code] ?? 0) + 1;
      }
      const moved = order.shift();
      order.push(moved);
      chart[moved] *= -1;
    }
  });
  return { sourceProfile: expected, cells, views, allPins, missingHits };
}

const input = spanSix ? "./projective-span-six.input.json" : "./projective-profile-orbits.input.json";
const raw = readFileSync(new URL(input, import.meta.url));
const blob = createHash("sha1").update("blob " + raw.length + "\0").update(raw).digest("hex");
assert.equal(blob, spanSix ? "c5f2c3b73627d38aec39c22a0cce5153f0132359" : "dcd138fe1fc7aff4a0eb45f0f5fba39f3e277173");
const inputs = JSON.parse(raw.toString("utf8"));
const result = inputs.map(inspect);
console.log(JSON.stringify(result, null, 2));
