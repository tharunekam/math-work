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
  const bins = data.bins;
  const rankOffset = BigInt(data.rankOffset);
  const maxRank = 2n ** BigInt(data.topExponent);
  const ranks = Array.from({length: bins + 1}, (_, index) => {
    const mantissa = BigInt(data.rankMantissas[index % data.m]);
    const shift = data.rankPrecision + Math.floor(index / data.m);
    const value = ((maxRank + rankOffset) * mantissa >> BigInt(shift)) - rankOffset;
    return value > 0n ? value : 0n;
  });
  const caps = ranks.map(rank => (rank + rankOffset) ** 3n);
  const testEndpoints = data.testEndpoints.map(([i,j]) => {
    if (!Number.isInteger(i) || !Number.isInteger(j) || i < 0 || j < 0 || i >= bins || j >= bins) {
      throw Error('invalid physical cutoff');
    }
    return caps[i] + caps[j];
  });
  const last = testEndpoints.length - 1;
  const heights = data.G.map(BigInt);
  const charges = data.charge.map(BigInt);
  const smooth = BigInt(data.H);
  const top = ranks[0];
  const bottom = ranks[bins];
  if (charges.length !== bins || heights.length !== testEndpoints.length ||
      top !== 2n ** BigInt(data.topExponent) || bottom !== 0n) {
    throw Error('incorrect table dimensions or rank endpoints');
  }

  let chargeMass = 0n;
  let signal = 0n;
  let testCost = (testEndpoints[last] + smooth) * heights[last] ** 2n;
  const maxCharge = charges.reduce((a, b) => a > b ? a : b);
  for (let i = 0; i < last; i++) {
    if (testEndpoints[i] < testEndpoints[i + 1] || heights[i] < 0n || heights[i] > heights[i + 1]) {
      throw Error('nonmonotone physical test');
    }
    testCost += (testEndpoints[i] - testEndpoints[i + 1]) * heights[i] ** 2n;
  }
  for (let i = 0; i < bins; i++) {
    const width = ranks[i] - ranks[i + 1];
    if (width <= 0n || charges[i] < 0n) {
      throw Error('invalid bin ' + i);
    }
    chargeMass += width * charges[i];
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
    rankOffset: rankOffset.toString(),
    Q: chargeMass.toString(), C: testCost.toString(), M: maxCharge.toString(),
    signal: signal.toString(), noiseCost: upper.toString(), signalSquared: squaredSignal.toString(),
    ratioPPB: (10n ** 9n * squaredSignal / upper).toString(),
    strict: upper < squaredSignal,
    endpointFit: 65n * (top + rankOffset) <= 64n * BigInt(data.guaranteedFraction) * rankOffset
  };
}

if (!process.argv[2]) throw Error('expected path to an additive-run JSON certificate');
const path = process.argv[2];
const data = JSON.parse(readFileSync(path, 'utf8'));
const actual = verify(data);
for (const [key, value] of Object.entries(actual)) {
  if (data.receipt[key] !== value) throw Error('replay mismatch for ' + key);
}
if (!actual.strict || !actual.endpointFit) throw Error('strict comparisons failed');
console.log(JSON.stringify(actual, null, 2));
