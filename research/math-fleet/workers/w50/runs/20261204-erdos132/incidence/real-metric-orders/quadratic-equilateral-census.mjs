// All arithmetic is in Q or its formal quadratic extension. Run with node.
import assert from 'node:assert/strict';

function squarefree(m) {
  for (let p = 2; p * p <= m; ++p) {
    if (m % (p * p) === 0) return false;
  }
  return true;
}

const counts = { dyadic: 0, ternaryRamified: 0, ternaryInert: 0, split: 0 };
for (let m = 2; m <= 10000; ++m) {
  if (!squarefree(m)) continue;
  if (m % 8 !== 5) ++counts.dyadic;
  else if (m % 3 !== 0) ++counts.ternaryRamified;
  else if ((m / 3) % 3 === 1) ++counts.ternaryInert;
  else {
    ++counts.split;
    assert.equal(m % 72, 69);
    const r = m / 3;
    const k = (r + 1) / 24;
    assert.ok(Number.isInteger(k));
    // Re(gamma)=(r-1)/(r+1). Verify 6 k (2 - 2 Re(gamma)) = 1.
    assert.equal(6 * k * (2 * (r + 1) - 2 * (r - 1)), r + 1);
    // gamma=(r-1-2 sqrt(-r))/(r+1) has norm one.
    assert.equal((r - 1) ** 2 + 4 * r, (r + 1) ** 2);
  }
}
assert.deepEqual(counts, { dyadic: 5066, ternaryRamified: 760, ternaryInert: 126, split: 130 });
for (const M of [6, 30, 210, 2310, 30030, 510510].map(BigInt)) {
  const r = 4n * M - 1n;
  assert.equal(r % 24n, 23n);
  assert.equal(M * (2n * (r + 1n) - 2n * (r - 1n)), r + 1n);
  assert.equal((r - 1n) ** 2n + 4n * r, (r + 1n) ** 2n);
}
console.log(JSON.stringify(counts));
