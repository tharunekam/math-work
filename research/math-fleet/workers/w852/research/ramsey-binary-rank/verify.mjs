function binomial(n, k) {
  let value = 1n;
  for (let j = 1n; j <= BigInt(k); j++) {
    value = value * (n - j + 1n) / j;
  }
  return value;
}

function spreadSize(m) {
  return m === 0 ? 1n : (1n << BigInt(m)) + 1n;
}

function capacity(k, r) {
  if (!r) return BigInt(k - 1);
  if (r % 2) return BigInt(2*k - 3) * spreadSize((r-1)/2);
  const alternating = BigInt(k-1) * spreadSize(r/2);
  const nonalternating = BigInt(3*k-5) * spreadSize((r-2)/2);
  return alternating > nonalternating ? alternating : nonalternating;
}

function test(k, r) {
  const pairs = k*(k-1)/2;
  const n = capacity(k,r) + 1n;
  const neighbors = BigInt(pairs) * binomial(n - 2n, k - 2);
  const bound = (1n << BigInt(pairs)) * 1000000n;
  if (2718282n * (neighbors + 1n) <= bound) return true;
  if (2718281n * (neighbors + 1n) > bound) return false;
  throw Error('Increase precision for ' + k);
}

const oddFailures = [], evenFailures = [];
let tests = 0;
for (let k = 5; k <= 511; k++) {
  const odd = k % 2 === 1;
  if (!test(k, k-(odd ? 4 : 3))) (odd ? oddFailures : evenFailures).push(k);
  tests++;
}
for (let k = 26; k <= 176; k += 2) {
  if (!test(k, k-4)) throw Error('Failed universal even rank bound at ' + k);
  tests++;
}
const lower = [6,18,43,102,205,282,565,798,1597,1640,2557,2989,5485,5605,
  8917,11005,17885,21725,30925,39109,49421,49421];
lower.forEach((bound, i) => {
  const k = i+3;
  if (capacity(k,k-3) >= BigInt(bound-1)) throw Error('Uncovered small k=' + k);
});
let factorial12 = 1n;
for (let j = 2n; j <= 12n; j++) factorial12 *= j;
let term = factorial12, partial = term;
for (let j = 1n; j <= 12n; j++) {
  term /= j;
  partial += term;
}
if (partial*1000000n <= 2718281n*factorial12 ||
    (169n*partial+14n)*1000000n >= 2718282n*169n*factorial12) throw Error('e bracket');
if ((2718282n*100n)**2n >= 8n*(97n*1000000n)**2n ||
    1020n > 2n**255n ||
    24n*binomial(512n,2)*97n**512n >= 100n**512n ||
    97n*513n >= 100n*511n) throw Error('tail');
if (oddFailures.at(-1) !== 11 || evenFailures.at(-1) !== 176) throw Error('endpoints');
console.log(JSON.stringify({localLemmaComparisons: tests, publishedBoundComparisons: lower.length,
  lastOddFailure: oddFailures.at(-1), lastEvenFailure: evenFailures.at(-1),
  firstEvenStrong: 178, analyticTailFrom: 512}, null, 2));
