import assert from "node:assert/strict";
import {pathToFileURL} from "node:url";

const chooseSix = [1n, 6n, 15n, 20n, 15n, 6n, 1n];
const chooseSeven = [1n, 7n, 21n, 35n, 35n, 21n, 7n, 1n];

function gcd(a, b) {
  while (b !== 0n) [a, b] = [b, a % b];
  return a;
}

function minimumOrder(S) {
  const cap = 512 * ((S - 2) * (S - 3) / 2 + 3);
  const threshold = q => (4 * q - 1) * (4 * q - 2) / 2 + 2;
  let q = Math.floor(Math.sqrt(2 * cap) / 4);
  while (threshold(q + 1) < cap) q++;
  while (threshold(q) >= cap) q--;
  assert.ok(threshold(q) < cap && threshold(q + 1) >= cap);
  return q;
}

// Return n! times the degree-n coefficient of the occupancy polynomial
// evaluated at QX. A nonempty selection at a label carries weight P/Q.
function mixedRecurrence(n, q, P, Q) {
  function scaledLabel(choices) {
    return choices.map((count, j) => j === 0 ? 1n : count * P * Q ** BigInt(j - 1));
  }
  const six = scaledLabel(chooseSix), seven = scaledLabel(chooseSeven);
  const product = Array(14).fill(0n), derivative = Array(14).fill(0n);
  for (let i = 0; i < six.length; i++) {
    for (let j = 0; j < seven.length; j++) {
      const value = six[i] * seven[j];
      product[i + j] += value;
      derivative[i + j] += BigInt((q - 60) * i + 60 * j) * value;
    }
  }
  const coefficients = [1n];
  for (let k = 1; k <= n; k++) {
    let sum = 0n, falling = 1n;
    for (let j = 1; j <= Math.min(13, k); j++) {
      sum += (derivative[j] - BigInt(k - j) * product[j]) * falling * coefficients[k - j];
      falling *= BigInt(k - j);
    }
    coefficients.push(sum);
  }
  return coefficients[n];
}

// A separate product expansion computes the two label populations first.
function convolvedRecurrence(n, q, P, Q) {
  function population(choices, copies) {
    const degree = choices.length - 1, coefficients = [1n];
    for (let k = 1; k <= Math.min(n, degree * copies); k++) {
      let sum = 0n, factor = 1n;
      for (let j = 1; j <= Math.min(degree, k); j++) {
        sum += BigInt((copies + 1) * j - k) * choices[j] * factor * coefficients[k - j];
        factor *= BigInt(k - j) * Q;
      }
      coefficients.push(P * sum);
    }
    return coefficients;
  }
  const six = population(chooseSix, q - 60), seven = population(chooseSeven, 60);
  let sum = 0n, choose = 1n;
  for (let j = 0; j < seven.length; j++) {
    sum += choose * (six[n - j] ?? 0n) * seven[j];
    choose = choose * BigInt(n - j) / BigInt(j + 1);
  }
  return sum;
}

function finiteBound(S, coefficient) {
  const r = Math.ceil(S / 2), q = minimumOrder(S), M = 6 * q + 60;
  assert.ok(q >= 300 && q > 200 + 3 * r);
  // x=2/5 gives A_6(x)=(7^6-5^6)/5^6. Any weight strictly between 0 and 1 is valid.
  let P = 15625n * BigInt(S), Q = 102024n * BigInt(4 * q - S);
  const common = gcd(P, Q);
  P /= common;
  Q /= common;
  assert.ok(0n < P && P < Q);
  const H = coefficient(r, q, P, Q);
  let factorial = 1n, falling = 1n;
  for (let j = 0; j < r; j++) {
    factorial *= BigInt(j + 1);
    falling *= BigInt(M - j);
  }
  const numerator = H ** 4n;
  const denominator = factorial * falling ** 3n * P ** BigInt(S) * Q ** BigInt(4 * r - S);
  assert.ok(H > 0n && numerator < denominator, "dense tuples at S=" + S);
  return Number((1000000n * numerator + denominator - 1n) / denominator);
}

function verifyTail() {
  // Positive fractions are compared by cross multiplication throughout.
  const t = 113n, u = 20n, R = 4097n, V = 8192n;
  const a6 = 7n ** 6n - 5n ** 6n, a6Den = 5n ** 6n;
  const extraNum = 60n * u * 2n * 7n ** 6n;
  const extraDen = 4096n * t * 5n ** 7n;
  assert.ok(50n * (a6 * extraDen + a6Den * extraNum) < 327n * a6Den * extraDen);
  assert.ok(1191n ** 2n * V * t < 200n ** 2n * 6n * (6n * V * t - R * u));
  assert.ok(1957n * 1000n > 2718n * 720n); // sixth partial sum for e
  // Raw bound for the base, using A<=327/50, e>2718/1000 and sqrt>1191/200.
  const baseNum = 16n * 327n ** 2n * R ** 3n * 1000n * 5n ** 4n * 200n ** 3n;
  const baseDen = 50n ** 2n * V ** 3n * 2718n * 2n ** 4n * 1191n ** 3n;
  const right = 59n, rightDen = 10n;
  const deltaNum = 6n * rightDen * t * t - right * u * u;
  const deltaDen = 24n * right * t * t;
  assert.ok(deltaNum > 0n);
  const expNum = 2n * deltaDen ** 2n + 2n * deltaNum * deltaDen + deltaNum ** 2n;
  assert.ok(100n * baseNum * u * (2n * deltaDen ** 2n) < 99n * baseDen * t * expNum);
  assert.ok(100n * baseNum * rightDen < 99n * baseDen * right);
  assert.ok(100n ** 70n > 2n * 99n ** 70n);
  assert.ok(27n * 140n ** 2n * 30n ** 2n < 2n ** 29n && 31n ** 2n < 2n * 30n ** 2n);
  const slack = s => 512n * ((s - 2n) * (s - 3n) + 6n) * 25n - 100n - (113n * s + 15n) ** 2n;
  assert.ok(slack(4096n) > 0n && slack(4097n) > slack(4096n));
  assert.ok(slack(4098n) + slack(4096n) > 2n * slack(4097n));
  // Pair collisions are bounded by 2*(5+425/(M-1))^2 for M>=1860.
  assert.ok(425n * 100n < 23n * 1859n && 2n * 523n ** 2n < 55n * 100n ** 2n);
}

export function verifyBound(independent = false) {
  verifyTail();
  const coefficient = independent ? convolvedRecurrence : mixedRecurrence;
  let maximumMillionths = 0, firstMaximum = 0;
  const sumsByResidue = Array(10).fill(0);
  for (let S = 58; S < 4096; S++) {
    const value = finiteBound(S, coefficient);
    if (value > maximumMillionths) {
      maximumMillionths = value;
      firstMaximum = S;
    }
    sumsByResidue[S % 10] += value;
  }
  return { ratio: 512, minimumS: 58, lastExactS: 4095, cases: 4038,
    firstQ: minimumOrder(58), maximumMillionths, firstMaximum, sumsByResidue };
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  const args = process.argv.slice(2);
  assert.ok(args.length === 0 || (args.length === 1 && args[0] === "--independent"));
  console.log(JSON.stringify(verifyBound(args.length === 1), null, 2));
}
