// Run with Node.js. All checks use integer arithmetic.
function choose(n, k) {
  if (n < BigInt(k)) return 0n;
  let value = 1n;
  for (let i = 1; i <= k; i++) {
    value = value * (n - BigInt(k - i)) / BigInt(i);
  }
  return value;
}

let checked = 0;
for (let k = 7; k <= 511; k += 2) {
  const half = (k - 5) / 2;
  const n = BigInt(3 * k - 5) * ((1n << BigInt(half)) + 1n) + 1n;
  const edges = BigInt(k * (k - 1) / 2);
  const count = choose(n - 2n, k - 2);
  if ((1n << edges) > 2n * edges * count) {
    throw new Error('Odd binomial obstruction failed at k=' + k);
  }
  checked++;
}
const small = choose(11n, 3);
if (small !== 165n || 1024n > 20n * small) throw new Error('k=5');
console.log(JSON.stringify({ odd_7_through_511: checked, k5_binomial: Number(small) }));
