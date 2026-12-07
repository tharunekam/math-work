import {readFileSync} from 'node:fs';

function integerSquareRoot(value) {
  if (value < 2n) return value;
  const bits = value.toString(2).length;
  let root = 1n << BigInt(Math.ceil(bits / 2));
  for (;;) {
    const next = (root + value / root) / 2n;
    if (next >= root) return root;
    root = next;
  }
}

function testLevel(endpoints, pairCap) {
  let low = 0;
  let high = endpoints.length;
  if (endpoints[0] < pairCap) throw Error('uncovered pair');
  while (high > low + 1) {
    const mid = Math.floor((high + low) / 2);
    if (endpoints[mid] >= pairCap) low = mid;
    else high = mid;
  }
  return low;
}

function verify(data) {
  const bins = data.m * data.L;
  const ranks = Array.from({length: bins + 1}, (_, index) => {
    const mantissa = BigInt(data.rankMantissas[index % data.m]);
    const shift = data.topExponent - Math.floor(index / data.m) - data.rankPrecision;
    return mantissa << BigInt(shift);
  });
  const caps = ranks.map(rank => rank ** 3n);
  const testEndpoints = caps.map(cap => 2n * cap);
  const heights = data.G.map(BigInt);
  const charges = data.charge.map(BigInt);
  const smooth = BigInt(data.H);
  const radius = BigInt(data.w);
  const numerator = (radius + 1n) ** 3n;
  const denominator = radius ** 3n;
  const top = ranks[0];
  const bottom = ranks[bins];
  if (charges.length !== bins || heights.length !== bins + 1 ||
      top !== 2n ** BigInt(data.topExponent) || bottom !== 2n ** BigInt(data.topExponent - data.L)) {
    throw Error('incorrect table dimensions or rank endpoints');
  }

  let chargeMass = 0n;
  let signal = 0n;
  let testCost = (testEndpoints[bins] + smooth) * heights[bins] ** 2n;
  const maxCharge = charges.reduce((a, b) => a > b ? a : b);
  for (let i = 0; i < bins; i++) {
    const width = ranks[i] - ranks[i + 1];
    if (width <= 0n || heights[i] < 0n || heights[i] > heights[i + 1] || charges[i] < 0n) {
      throw Error('invalid bin ' + i);
    }
    chargeMass += width * charges[i];
    testCost += (testEndpoints[i] - testEndpoints[i + 1]) * heights[i] ** 2n;
    for (let j = 0; j <= i; j++) {
      const level = testLevel(testEndpoints, caps[i] + caps[j]);
      const budget = 2n * (charges[i] + charges[j]);
      const coefficient = integerSquareRoot(budget);
      if (coefficient ** 2n > budget || (coefficient + 1n) ** 2n <= budget) {
        throw Error('incorrect pair coefficient');
      }
      const orientations = i === j ? 1n : 2n;
      const otherWidth = ranks[j] - ranks[j + 1];
      signal += orientations * width * otherWidth * coefficient * heights[level];
    }
  }
  const upper = (8n * smooth ** 2n * chargeMass + 16n * top ** 3n * maxCharge * smooth) * testCost;
  const squaredSignal = (smooth * signal) ** 2n;
  return {
    terms: bins ** 2,
    rankBottom: bottom.toString(), rankTop: top.toString(),
    p: numerator.toString(), q: denominator.toString(),
    Q: chargeMass.toString(), C: testCost.toString(), M: maxCharge.toString(),
    signal: signal.toString(), noiseCost: upper.toString(), signalSquared: squaredSignal.toString(),
    ratioPPB: (10n ** 9n * squaredSignal / upper).toString(),
    strict: numerator * upper < denominator * squaredSignal,
    endpointFit: 65n * (radius + 1n) * top <= 64n * 2n ** 17n * bottom
  };
}

const path = new URL('uniform-cubic-runs-17.json', import.meta.url);
const data = JSON.parse(readFileSync(path, 'utf8'));
const actual = verify(data);
for (const [key, value] of Object.entries(actual)) {
  if (data.receipt[key] !== value) throw Error('replay mismatch for ' + key);
}
if (!actual.strict || !actual.endpointFit) throw Error('strict comparisons failed');
console.log(JSON.stringify(actual, null, 2));
