import {pathToFileURL} from 'node:url';

function gcd(a, b) {
  while (b !== 0) [a, b] = [b, a % b];
  return a;
}

function check(condition, message) {
  if (!condition) throw new Error(message);
}

// Compute the old wheel directly by the Euclidean algorithm.
function reducedGaps(P) {
  const gaps = [];
  let previous = 1;
  for (let x = 2; x <= P; ++x) {
    if (gcd(x, P) !== 1) continue;
    gaps.push(x - previous);
    previous = x;
  }
  gaps.push(P + 1 - previous);
  return gaps;
}

function add(histogram, length, count = 1) {
  if (count !== 0) histogram.set(length, (histogram.get(length) || 0) + count);
}

function entries(histogram) {
  return Array.from(histogram).sort(([a], [b]) => a - b);
}

// Use only old gap sizes and their cyclic order.  Indices start at the residue 1.
function lift(P, q, gaps) {
  check(gcd(P, q) === 1, "the residue phases must be distinct");
  const histogram = new Map();
  const size = gaps.length;
  let first = -1, nondivisible = 0, oldMaximum = 0, adjacentMaximum = 0;
  for (let i = 0; i < size; ++i) {
    const g = gaps[i], distinct = g % q !== 0;
    add(histogram, g, q - (distinct ? 2 : 1));
    oldMaximum = Math.max(oldMaximum, g);
    adjacentMaximum = Math.max(adjacentMaximum, g + gaps[(i + 1) % size]);
    if (distinct) {
      ++nondivisible;
      if (first === -1) first = i;
    }
  }
  check(first >= 0, "q divides P if every old gap is divisible by q");
  let i = first, sum = gaps[first], span = 1;
  let max = 0, witnessIndex = -1, witnessSpan = 0, longestDeletedRun = 0;
  for (let step = 1; step <= size; ++step) {
    const j = (first + step) % size;
    sum += gaps[j];
    ++span;
    if (gaps[j] % q === 0) continue;
    add(histogram, sum);
    longestDeletedRun = Math.max(longestDeletedRun, span - 1);
    if (sum > max) {
      max = sum;
      witnessIndex = i;
      witnessSpan = span;
    }
    i = j;
    sum = gaps[j];
    span = 1;
  }
  let oldLeft = 1;
  for (let k = 0; k < witnessIndex; ++k) oldLeft += gaps[k];
  let copy = 0;
  while ((oldLeft + gaps[witnessIndex] + copy * P) % q !== 0) ++copy;
  check(copy < q, "missing translated closure");
  const left = oldLeft + copy * P, right = left + max;
  check(gcd(left, P * q) === 1 && gcd(right, P * q) === 1, "bad endpoints");
  for (let x = left + 1; x < right; ++x)
    check(gcd(x, P * q) !== 1, "a unit survives strictly inside the gap");
  return {histogram: entries(histogram), oldMaximum, adjacentMaximum, newMaximum: max,
    longestDeletedRun, joinedGaps: nondivisible, maximumWitness: {left, right,
      oldGaps: Array.from({length: witnessSpan}, (_, k) => gaps[(witnessIndex + k) % size])}};
}

// Independently construct the new wheel by marking multiples of its prime factors.
// This procedure never uses the lifting recursion or the old wheel.
function sieveHistogram(modulus, primes) {
  const composite = new Uint8Array(modulus + 1);
  for (const prime of primes)
    for (let i = prime; i <= modulus; i += prime) composite[i] = 1;
  const histogram = new Map();
  let previous = 1;
  for (let i = 2; i <= modulus; ++i) {
    if (composite[i] !== 0) continue;
    add(histogram, i - previous);
    previous = i;
  }
  add(histogram, modulus + 1 - previous);
  return entries(histogram);
}

function evaluate(P, primeFactors, q) {
  const old = reducedGaps(P), result = lift(P, q, old);
  const independent = sieveHistogram(P * q, [...primeFactors, q]);
  check(JSON.stringify(result.histogram) === JSON.stringify(independent), "histogram mismatch");
  const population = result.histogram.reduce((s, [, n]) => s + n, 0);
  const totalLength = result.histogram.reduce((s, [g, n]) => s + g * n, 0);
  check(population === old.length * (q - 1) && totalLength === P * q, "conservation failed");
  check(independent[independent.length - 1][0] === result.newMaximum, "max mismatch");
  return {P, q, newModulus: P * q, oldPopulation: old.length, population, totalLength, ...result};
}

function runCensus() {
  const smallPrimes = [2, 3, 5, 7, 11, 13];
  let fullHistogramComparisons = 0, multipleDeletionExamples = 0;
  const orderedPrimorials = [];
  for (let mask = 0; mask < 1 << smallPrimes.length; ++mask) {
    const factors = smallPrimes.filter((_, i) => (mask & (1 << i)) !== 0);
    const P = factors.reduce((a, b) => a * b, 1);
    if (P > 5000) continue;
    for (const q of smallPrimes) {
      if (factors.includes(q)) continue;
      const result = evaluate(P, factors, q);
      ++fullHistogramComparisons;
      if (result.longestDeletedRun > 1) ++multipleDeletionExamples;
    }
  }
  let P = 1;
  const pre = [];
  for (const q of [2, 3, 5, 7, 11, 13, 17, 19]) {
    orderedPrimorials.push(evaluate(P, pre, q));
    pre.push(q);
    P *= q;
  }
  const example = evaluate(70, [2, 5, 7], 3);
  check(example.adjacentMaximum === 8 && example.newMaximum === 10, "example failed");
  return {squarefreeSubsets: {primePool: smallPrimes, maxOldModulus: 5000,
    fullHistogramComparisons, multipleDeletionExamples}, orderedPrimorials,
    outOfOrderExample: example};
}

export {check,gcd,lift,reducedGaps,runCensus};

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href)
  console.log(JSON.stringify(runCensus(), null, 2));
