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

function directWitness(lag, sites, word, observations) {
  const low = mask(sites);
  let a = 0n;
  let b = word;
  for (let time = 1; time <= observations * lag; time++) {
    a = (a ^ ((a | b) << 1n)) & low;
    b = (b ^ (a | (b << 1n))) & low;
    if (time % lag === 0 && a !== 0n) throw new Error("Witness failed.");
  }
}

function search(rank, pairRule, grouped, observations) {
  const lag = 2 ** rank;
  const root = {period: 1, a: 0n, b: 1n, word: 1n, width: 1, modulus: 2, units: [1]};
  const stack = [root];
  const counts = [];
  let witness;
  let largestLivePeriod = 1;
  while (stack.length) {
    const parent = stack.pop();
    const {period, a, b, word, width, modulus, units} = parent;
    largestLivePeriod = Math.max(largestLivePeriod, period);
    if (width > counts.length) {
      counts.push(0);
      witness = {width, unit: units[0], wordHex: word.toString(16)};
    }
    counts[width - 1]++;
    const [childPeriod, newA, newB] = pairRule(period, a, b);
    const nextModulus = Math.max(2, modulus, childPeriod / lag);
    const nextUnits = [];
    for (const residue of units) {
      for (let u = residue; u < nextModulus; u += modulus) {
        const reads = Array.from({length:observations}, (_, i) => BigInt(((i + 1) * lag * u) % childPeriod));
        if (reads.every(t => ((newA >> t) & 1n) === 0n)) nextUnits.push(u);
      }
    }
    if (!nextUnits.length) continue;
    const choices = grouped ? [nextUnits] : nextUnits.map(u => [u]);
    for (const positiveUnits of choices) {
      const common = {period: childPeriod, a: newA, width: width + 1,
        modulus: nextModulus, units: positiveUnits};
      stack.push({...common, b: newB, word});
      stack.push({...common, b: newB ^ mask(childPeriod), word: word | (1n << BigInt(width))});
    }
  }
  directWitness(lag * witness.unit, witness.width, BigInt("0x" + witness.wordHex), observations);
  return {counts, largestLivePeriod, witness};
}

function check(rank, observations = 3) {
  if (observations !== 2 && observations !== 3) throw new Error("Choose two or three later observations.");
  const split = search(rank, integratePair, false, observations);
  const grouped = search(rank, minimalPair, true, observations);
  if (split.counts.length !== grouped.counts.length) throw new Error("Threshold disagreement.");
  return {rank, firstImpossibleWidth: grouped.counts.length + 1,
    separatePhaseNodes: split.counts.reduce((a, b) => a + b, 0),
    distinctPrefixWords: grouped.counts.reduce((a, b) => a + b, 0),
    largestLiveTemporalPeriod: grouped.largestLivePeriod, witness: grouped.witness,
    phaseNodeCounts: split.counts, prefixWordCounts: grouped.counts};
}

if (typeof module !== "undefined") {
  module.exports = {check};
  if (require.main === module) {
    const maxRank = process.argv[2] === undefined ? 13 : Number(process.argv[2]);
    if (!Number.isInteger(maxRank) || maxRank < 0 || maxRank > 13) throw new Error("Invalid rank.");
    for (let r = 0; r <= maxRank; r++) console.log(JSON.stringify(check(r)));
  }
}
