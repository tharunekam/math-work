// All arithmetic after parameter selection is exact bigint arithmetic.
import assert from "node:assert/strict";

const A = 2n ** 32n;
const B = A - 1n;
const a = B ** 2n;
const b = A ** 2n;
const J = 2n ** 76n;
const M = 30n * A;
const z = 4n ** 30n;
const D = 2n ** 35n;
const kept = D - 3n;
const power = (base, k) => base ** BigInt(k);
const gap = k => power(b, k) - power(a, k);
const lower = k => (z - 1n) * power(b, k) / (z * gap(k));
const upper = k => (power(b, k) + gap(k) - 1n) / gap(k);
const F = 16n * lower(1) + 8n * lower(3) + 6n * lower(9)
  - 2n * upper(5) - 12n * upper(7) - 8n;
assert.equal(F, 36977623178n);
const X = B ** 6n * (J - M - A);
const delta = A ** 4n - B ** 4n;
const cost = D ** 2n * (8n * J * delta + 16n * A ** 4n)
  * (J * (A ** 12n - B ** 12n) + 2n * A ** 12n);
const top = delta ** 4n * 2n * kept ** 2n * (X * F) ** 2n;
const bot = cost * (8n * A ** 6n) ** 2n;
const q = 10n ** 15n;
const p = top * q / bot;
assert.equal(p, 1544247915653983n);
assert.ok(p * bot < q * top && q * top < (p + 1n) * bot);
let examples = 0;
for (let v = 1n; v <= 32n; ++v) {
  for (let u = 0n; u <= v; ++u) {
    const m = u ** 2n * (v ** 2n - u ** 2n);
    const n = v ** 4n;
    const c = n - m;
    const angular = 8n * n ** 2n + 4n * m * n + 3n * m ** 2n;
    assert.ok(c * angular ** 2n <= 64n * n ** 5n);
    assert.equal(u * angular + u ** 5n * v ** 4n + 6n * u ** 7n * v ** 2n,
      8n * u * v ** 8n + 4n * u ** 3n * v ** 6n + 3n * u ** 9n);
    examples++;
  }
}
console.log(JSON.stringify({node:process.version, price:[String(p),String(q)],
  moments:[1,3,9].map(k=>String(lower(k))).concat([5,7].map(k=>String(upper(k)))),
  angular_examples:examples, second_order_limit:"51076/33075"},null,2));
