"use strict";

const masks = new Map();
function mask(width) {
  if (!masks.has(width)) masks.set(width, (1n << BigInt(width)) - 1n);
  return masks.get(width);
}

function prefix(bits, width) {
  const low = mask(width);
  bits &= low;
  for (let shift = 1; shift < width; shift *= 2) {
    bits = (bits ^ (bits << BigInt(shift))) & low;
  }
  return bits;
}

// A periodic forcing of period p has an exclusive integral of period p
// when the forcing parity is zero, and of period 2p otherwise.
function periodicIntegral(forcing, period) {
  const inclusive = prefix(forcing, period);
  const first = (inclusive << 1n) & mask(period);
  if (!(inclusive >> BigInt(period - 1))) return [period, first];
  return [2 * period, first | ((first ^ mask(period)) << BigInt(period))];
}

function integratePair(period, a, b) {
  const [aPeriod, newA] = periodicIntegral(a | b, period);
  const westB = aPeriod === period ? b : b | (b << BigInt(period));
  const [nextPeriod, newB] = periodicIntegral((newA >> 1n) | westB, aPeriod);
  const aWindow = nextPeriod === aPeriod ? newA : newA | (newA << BigInt(aPeriod));
  return [nextPeriod, aWindow, newB];
}

// Independently replay the original recurrence for four copies of the
// western period, then find the least common period of the two output words.
function repeatFour(bits, period) {
  const twice = bits | (bits << BigInt(period));
  return twice | (twice << BigInt(2 * period));
}

function minimalPair(period, a, b) {
  let width = 4 * period;
  let newA = prefix(repeatFour(a | b, period) << 1n, width);
  let newB = prefix(newA | (repeatFour(b, period) << 1n), width);
  while (width > 1) {
    const half = width / 2;
    const low = mask(half);
    if ((newA >> BigInt(half)) !== (newA & low) ||
        (newB >> BigInt(half)) !== (newB & low)) break;
    newA &= low;
    newB &= low;
    width = half;
  }
  return [width, newA, newB];
}


// A prefix orbit is described by its common temporal period and by the set of
// phases at which the first track is blank on the entire current prefix.
// For this periodic sequence the net excess in a full period is nonpositive.
// A nonempty maximizing interval can therefore start and end at hits and
// cover at most one period. The second copy accounts for wraparound.
function windowExcess(times, period, denominator) {
  if (times.length === 0) return 0;
  let best = 0;
  let least = 0;
  for (let j = 0; j < 2 * times.length; j++) {
    const index = j % times.length;
    const time = times[index] + (j >= times.length ? period : 0);
    const value = denominator * j - time;
    if (j === 0 || value < least) least = value;
    best = Math.max(best, value - least + denominator - 1);
  }
  return best;
}

// Scan gaps around the temporal circle. Starting at a hit contributes D-1.
// Extending to the next hit changes the excess by D minus their distance.
// The best cyclic block of these signed gap increments is a linear maximum
// or the complement of a minimum block in one full period.
function windowExcessByGaps(times, period, denominator) {
  if (times.length === 0) return 0;
  let total = 0;
  let maxEnd = 0;
  let minEnd = 0;
  let best = 0;
  let worst = 0;
  for (let i = 0; i < times.length; i++) {
    const next = i + 1 === times.length ? times[0] + period : times[i+1];
    const delta = denominator - (next - times[i]);
    total += delta;
    maxEnd = Math.max(0, maxEnd + delta);
    minEnd = Math.min(0, minEnd + delta);
    best = Math.max(best,maxEnd);
    worst = Math.min(worst,minEnd);
  }
  return denominator - 1 + Math.max(best,total - worst);
}

function certifyUpper(width, denominator, pairRule) {
  let nodes = 0;
  let pruned = 0;
  let intervalConstant = 0;
  const stack = [{period: 1, a: 0n, b: 1n, sites: 1, hits: [0]}];
  while (stack.length) {
    const {period, a, b, sites, hits} = stack.pop();
    nodes++;
    if (BigInt(hits.length) * BigInt(denominator) <= BigInt(period)) {
      const one = windowExcess(hits, period, denominator);
      const two = windowExcessByGaps(hits, period, denominator);
      if (one !== two) throw new Error("Circular interval maxima disagree.");
      intervalConstant = Math.max(intervalConstant, one);
      pruned++;
      continue;
    }
    if (sites === width) throw new Error("Supplied bound is too small.");
    let [nextPeriod, nextA, nextB] = pairRule(period, a, b);
    // The last column can have a shorter period than the full western prefix.
    while (nextPeriod < period) {
      nextA |= nextA << BigInt(nextPeriod);
      nextB |= nextB << BigInt(nextPeriod);
      nextPeriod *= 2;
    }
    const allowed = [];
    for (let shift = 0; shift < nextPeriod; shift += period) {
      for (const t of hits) {
        if (((nextA >> BigInt(shift+t)) & 1n) === 0n) allowed.push(shift+t);
      }
    }
    const common = {period: nextPeriod, a: nextA, sites: sites + 1, hits: allowed};
    stack.push({...common, b: nextB}, {...common, b: nextB ^ mask(nextPeriod)});
  }
  return {nodes, pruned, intervalConstant};
}

function checkWitness(width, wordHex, period, denominator) {
  const low = mask(width);
  const initial = BigInt("0x" + wordHex);
  let a = 0n;
  let b = initial;
  const blankTimes = [];
  for (let t = 0; t < period; t++) {
    if (a === 0n) blankTimes.push(t);
    a = (a ^ ((a | b) << 1n)) & low;
    b = (b ^ (a | (b << 1n))) & low;
  }
  if (a !== 0n || b !== initial || blankTimes.length * denominator !== period) {
    throw new Error("Witness failed the complete spatial cycle check.");
  }
  return blankTimes;
}

function run() {
  const cases = [
    {width: 36, denominator: 4096, wordHex: "29bdfea57", period: 8192},
    {width: 40, denominator: 8192, wordHex: "e919a44fe7", period: 16384},
    {width: 44, denominator: 16384, wordHex: "fa31a92c2c7", period: 65536}
  ];
  return cases.map(c => {
    const upper1 = certifyUpper(c.width,c.denominator,integratePair);
    const upper2 = certifyUpper(c.width,c.denominator,minimalPair);
    if (upper1.intervalConstant !== upper2.intervalConstant) throw new Error("Prefix interval bounds disagree.");
    const blankTimes = checkWitness(c.width,c.wordHex,c.period,c.denominator);
    return {...c, upper1, upper2, blankTimes};
  });
}
if (typeof module !== "undefined") {
  module.exports = {run};
  if (require.main === module) console.log(JSON.stringify(run(), null, 2));
}
