// Exact integer replay of the coordinate-rank inequalities for Erdos 132.
import assert from 'node:assert/strict';

function isqrt(n) {
  if (n < 2n) return n;
  let upper = 1n << BigInt(Math.ceil(n.toString(2).length / 2));
  for (;;) {
    const next = (upper + n / upper) / 2n;
    if (next >= upper) return upper;
    upper = next;
  }
}

function lower(n) {
  const radicand = n * n * (8n * (n - 1n) + 1n);
  const root = isqrt(radicand);
  assert(root * root <= radicand && radicand < (root + 1n) ** 2n);
  const cap = (n + root) / 4n;
  const edges = n * (n - 1n) / 2n - n * n / 3n;
  assert(cap ** 2n <= n ** 3n);
  assert(4n * cap ** 2n <= 2n * n * cap + 2n * n ** 2n * (n - 1n));
  assert(4n * (cap + 1n) ** 2n > 2n * n * (cap + 1n) + 2n * n ** 2n * (n - 1n));
  const twiceRank = n + n % 2n;
  const numerator = 2n * edges + cap * (twiceRank - n - 4n);
  const leastR = numerator <= 0n ? 0n : (numerator + 2n * cap - 1n) / (2n * cap);
  const possible = r => 2n * edges + cap * twiceRank <= cap * (n + 2n * r + 4n);
  assert(possible(leastR) && (leastR === 0n || !possible(leastR - 1n)));
  assert(n <= 36n * (leastR + 2n) ** 2n + 5n);
  return {n, cap, edges, leastR};
}

const last = Array(16).fill(0n);
const boundary = [];
let coarse = 0n;
for (let n = 2n; n <= 100000n; n++) {
  const row = lower(n);
  for (let m = 1; m <= last.length; m++) if (row.leastR < BigInt(m)) last[m-1] = n;
  if (row.edges <= 3n * row.cap) coarse = n;
  if (n >= 173n && n <= 177n) boundary.push(row);
}
assert.equal(last[1], 174n);
assert.equal(coarse, 175n);
console.log(JSON.stringify({range:[2,100000],checked_orders:99999,
  lower_bound:'least integer R consistent with the rank inequality at t=ceil(n/2)',
  last_order_with_fewer_in_tested_range:last,
  last_order_allowing_three_cap_without_parity:coarse,boundary},
  (_,v) => typeof v === 'bigint' ? Number(v) : v, 2));
