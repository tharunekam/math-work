// Run with Node.js. Every bound on a real geometric weight is an integer interval.
const scale = 2n ** 80n;

function integerSqrt(value) {
  if (value < 2n) return value;
  let root = 1n << BigInt(Math.ceil(value.toString(2).length / 2));
  for (;;) {
    const next = (root + value / root) / 2n;
    if (next >= root) return root;
    root = next;
  }
}

function powerBounds(base, exponentLimit) {
  const numerator = BigInt(base - 1);
  const denominator = BigInt(base);
  const lower = [scale * numerator / denominator];
  const upper = [(scale * numerator + denominator - 1n) / denominator];
  while (2 ** lower.length <= exponentLimit) {
    const lastLower = lower.at(-1);
    const lastUpper = upper.at(-1);
    lower.push(lastLower * lastLower / scale);
    upper.push((lastUpper * lastUpper + scale - 1n) / scale);
  }
  return function bound(exponent, roundUp) {
    let product = scale;
    for (let bit = 0; exponent; bit++, exponent = Math.floor(exponent / 2)) {
      if (exponent % 2 === 0) continue;
      product = roundUp
        ? (product * upper[bit] + scale - 1n) / scale
        : product * lower[bit] / scale;
    }
    return product;
  };
}

function certify(base, binCount, lastOffset, blockWidth, radius, priceNum, priceDen) {
  const A = BigInt(base);
  const B = A - 1n;
  const J = BigInt(binCount);
  const D = BigInt(radius);
  const bound = powerBounds(base, 12 * (lastOffset + base + 1));
  let previousShift = base;
  let initialShift;
  let blockCount = 0;
  let lowerSignal = 0n;
  for (let first = 0; first <= lastOffset;) {
    const last = first === 0 ? 0 : Math.min(first + blockWidth - 1, lastOffset);
    const factor = scale + bound(12 * first, true);
    let lo = 1;
    let hi = previousShift;
    while (lo < hi) {
      const mid = Math.floor((lo + hi) / 2);
      if (bound(12 * mid, true) * factor <= scale ** 2n) hi = mid;
      else lo = mid + 1;
    }
    const shift = lo;
    if (bound(12 * shift, true) * factor > scale ** 2n || last + shift >= binCount)
      throw Error("Failed physical-sum or bin-index bound");
    if (first === 0) initialShift = shift;
    previousShift = shift;
    const u = bound(4 * last, false);
    const v = bound(2 * last, false);
    const squaredNorm = u * u + v * v;
    const x = integerSqrt(2n * D ** 2n * u ** 2n / squaredNorm);
    const y = integerSqrt(2n * D ** 2n * v ** 2n / squaredNorm);
    if (x ** 2n + y ** 2n > 2n * D ** 2n) throw Error("Failed pair-charge bound");
    const multiplicity = BigInt((last - first + 1) * (first === 0 ? 1 : 2));
    const charge = x * bound(4 * last + 6 * shift, false)
      + y * bound(2 * last + 6 * shift, false);
    lowerSignal += multiplicity * (J - BigInt(last + shift)) * charge;
    first = last + 1;
    blockCount++;
  }
  const rankWidth = A ** 4n - B ** 4n;
  const timeWidth = A ** 12n - B ** 12n;
  const lower = rankWidth ** 4n * lowerSignal ** 2n;
  const upper = D ** 2n * scale ** 2n
    * (8n * J * rankWidth + 16n * A ** 4n) * (J * timeWidth + 2n * A ** 12n);
  if (BigInt(priceDen) * lower <= BigInt(priceNum) * upper) throw Error("Failed strict price");
  return {base, binCount, lastOffset, blockWidth, radius, priceNum, priceDen, blockCount,
    initialShift, scale: scale.toString(), lowerSignal: lowerSignal.toString(),
    lower: lower.toString(), upper: upper.toString(),
    ratioFloorTrillionths: (10n ** 12n * lower / upper).toString(),
    marginPpm: ((BigInt(priceDen) * lower - BigInt(priceNum) * upper) * 1000000n
      / (BigInt(priceNum) * upper)).toString()};
}

const small = certify(4096, 8388608, 24576, 4, 4096, 77, 50);
const large = certify(262144, 68719476736, 2621440, 4, 131072, 31, 20);
console.log(JSON.stringify({small, large}, null, 2));
