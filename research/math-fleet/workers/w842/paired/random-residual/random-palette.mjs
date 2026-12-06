import assert from "node:assert/strict";
import {pathToFileURL} from "node:url";

const triangle = n => n * (n - 1) / 2;

function choose(n, k) {
  if (k < 0 || k > n) return 0n;
  k = Math.min(k, n - k);
  let value = 1n;
  for (let i = 1; i <= k; i++) value = value * BigInt(n - i + 1) / BigInt(i);
  return value;
}

// The first four modes are baseline, one shared, all distinct, and smaller endpoint.
function insideA(mode, x) {
  return [0, Number(x >= 2), triangle(x), Math.max(0, x - 1)][mode];
}

// Distinct attachment colors are indexed by the finite anchor.
function attachment(mode, x) {
  return [0, Number(x > 0), x][mode];
}

export function certifyRandomPalette(config) {
  const {target, total, a, b, r, aa, at, bt} = config;
  for (const n of [target, total, a, b, r, aa, at, bt]) {
    assert.ok(Number.isSafeInteger(n) && n >= 0);
  }
  assert.ok(target >= 3 && total > target && r >= 2 && b >= 2);
  assert.ok(aa <= 3 && at <= 2 && bt <= 2 && r <= triangle(b));

  const base = (x, y) => 1 + insideA(aa, x) + attachment(at, x) + attachment(bt, y) + x * y;
  assert.ok([triangle(a), triangle(b), a * b, base(a, b) + r].every(Number.isSafeInteger));
  assert.equal(base(a, b) + r, total);
  const smallest = Array(r + 1).fill(Infinity);
  for (let x = 0; x <= a; x++) {
    for (let y = 0; y <= b; y++) {
      const needed = target - base(x, y);
      if (y < 2) {
        if (needed === 0) return {certified: false, reason: "deterministic subset", x, y};
      } else if (needed >= 1 && needed <= Math.min(r, triangle(y))) {
        if (needed === r) return {certified: false, reason: "unrestricted random palette", x, y};
        smallest[needed] = Math.min(smallest[needed], y);
      }
    }
  }

  // A bad y-subset contains a smallest[z]-subset using at most z colors.
  // Every term now has denominator r raised to the number of B edges.
  const R = BigInt(r);
  const slots = BigInt(triangle(b));
  const denominator = R ** slots;
  let numerator = R * (R - 1n) ** slots;
  const restrictions = [];
  for (let z = 1; z < r; z++) {
    const y = smallest[z];
    if (!Number.isFinite(y)) continue;
    const exponent = BigInt(triangle(y));
    numerator += choose(r, z) * choose(b, y) * BigInt(z) ** exponent * R ** (slots - exponent);
    restrictions.push([z, y]);
  }
  // A rational upper bound rounded upwards to the nearest millionth.
  const upperMillionths = (1000000n * numerator + denominator - 1n) / denominator;
  return {certified: numerator < denominator, restrictions, upperMillionths: upperMillionths.toString()};
}

export function verifyRandomRegression() {
  const config = {target: 656, total: 12941, a: 23, b: 562, r: 11, aa: 1, at: 1, bt: 1};
  const witness = certifyRandomPalette(config);
  assert.ok(witness.certified);
  assert.deepEqual(witness.restrictions, [[1,31],[2,50],[3,59],[4,36],[6,34],[7,43],[8,28],[10,107]]);
  assert.ok(BigInt(witness.upperMillionths) < 90000n);
  return {config, witness};
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  console.log(JSON.stringify(verifyRandomRegression(), null, 2));
}
