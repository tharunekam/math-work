// Enumerate the necessary orbit conditions for mixed denominators whose largest prime is P.
// This enumerates denominator patterns. A pattern is not a pair of compatible words.
const P = 56598313;
const optional = [7, 11, 13, 23, 31, 127, 487, 599];
function factors(n) {
  const result = new Map();
  for (let d = 2; d * d <= n; d++) {
    while (n % d === 0) {
      result.set(d, (result.get(d) || 0) + 1);
      n /= d;
    }
  }
  if (n > 1) result.set(n, 1);
  return result;
}
function powMod(base, exponent, modulus) {
  let result = 1n;
  while (exponent) {
    if (exponent % 2n) result = result * base % modulus;
    exponent /= 2n;
    base = base * base % modulus;
  }
  return result;
}
function orderAtPrime(p) {
  let order = p - 1;
  for (const q of factors(order).keys()) {
    while (order % q === 0 && powMod(10n, BigInt(order / q), BigInt(p)) === 1n) order /= q;
  }
  return order;
}
function patterns() {
  const primes = [3, ...optional, P];
  const orders = Object.fromEntries(primes.map(p => [p, orderAtPrime(p)]));
  const orderFactors = Object.fromEntries(primes.map(p => [p, factors(orders[p])]));
  const histogram = [0, 0, 0, 0, 0];
  const denominators = [];
  for (let mask = 0; mask < 2 ** optional.length; mask++) {
    const selected = optional.filter((_, index) => mask & 2 ** index);
    selected.push(P);
    for (let a = 0; a <= 4; a++) {
      const entries = selected.map(p => [p, 1]);
      if (a) entries.push([3, a]);
      const allowed = entries.every(([p, exponent]) => {
        // The kernel of reduction mod a distinct prime q has q-power order.
        // Hence it does not affect the p-valuation of ord_(q^j)(10).
        const k = Math.max(0, ...entries.filter(([q]) => q !== p).map(([q]) => orderFactors[q].get(p) || 0));
        const t = [3, 487, P].includes(p) ? 2 : 1;
        const excess = Math.max(0, 2 * exponent - t - k);
        return p === 3 ? excess <= 2 : excess === 0;
      });
      if (allowed) {
        histogram[a]++;
        denominators.push(entries.reduce((v, [p, exponent]) => v * BigInt(p) ** BigInt(exponent), 1n));
      }
    }
  }
  denominators.sort((x, y) => x < y ? -1 : x > y ? 1 : 0);
  return {orders, histogram, count: denominators.length, smallest: String(denominators[0]),
    smallestMixed: String(denominators[1]), largest: String(denominators[denominators.length - 1])};
}
const result = patterns();
if (result.count !== 336 || String(result.histogram) !== "84,84,84,42,42") throw Error("pattern census changed");
console.log(JSON.stringify(result, null, 2));
