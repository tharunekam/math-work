import {strict as assert} from "node:assert";

/** Compare ordered insertion of occupied sites against reconstruction from
 * each eastern cone extension. Both simulate Rule 30 directly. */

function searchByBlackSites(maxBudget, cutoff) {
  const centerIndex = BigInt(cutoff + 1);
  const origin = 1n << centerIndex;
  const results = Array.from({length: maxBudget + 1}, (_, budget) => ({
    budget, checked: 0, first_empty: 0, maximizers: 0, first_witness: null
  }));

  function firstMismatch(initialRow) {
    let row = initialRow;
    for (let time = 0; time <= cutoff; time++) {
      const center = Boolean((row >> centerIndex) & 1n);
      if (center !== (time % 2 === 0)) return time;
      row = (row << 1n) ^ (row | (row >> 1n));
    }
    throw new Error("The requested time cutoff was exhausted.");
  }

  function visit(population, lastBit, seed, row) {
    const failure = firstMismatch(row);
    const result = results[population];
    result.checked++;
    if (failure > result.first_empty) {
      result.first_empty = failure;
      result.maximizers = 1;
      result.first_witness = seed.toString();
    } else if (failure === result.first_empty) {
      result.maximizers++;
    }
    if (population === maxBudget) return;
    // Any later extension that repairs this failure has another occupied
    // site in the radius-failure light cone. Bits 2j and 2j+1 encode west
    // and east at distance j+1. Inserting them in increasing order avoids duplicates.
    for (let bit = lastBit + 1; bit < 2 * failure; bit++) {
      const distance = Math.floor(bit / 2) + 1;
      const position = bit % 2 === 0 ? -distance : distance;
      const newSeed = seed | (1n << BigInt(bit));
      const newRow = row | (1n << (centerIndex + BigInt(position)));
      visit(population + 1, bit, newSeed, newRow);
    }
  }

  visit(0, -1, 0n, origin);
  return results;
}

function inverseFrontiers(cap, limit) {
  if (!Number.isInteger(cap) || cap < 0 || cap >= 64) throw new RangeError("Population must fit in six bits.");
  const histograms = [];
  // Low six bits store population. Above them is the full row, from west to east.
  let states = [1n << 6n];
  for (let h = 1; h <= limit; h++) {
    const multiplicities = Array(cap + 1).fill(0);
    const next = [];
    const easternBit = 1n << BigInt(2 * h);
    const expected = h % 2 === 0 ? 1n : 0n;
    for (const packed of states) {
      const previousMass = Number(packed & 63n);
      const shifted = (packed >> 6n) << 1n;
      for (let east = 0; east <= 1 && previousMass + east <= cap; east++) {
        const initial = east === 1 ? shifted | easternBit : shifted;
        let triangle = initial;
        for (let t = 0; t < h; t++) {
          triangle = triangle ^ ((triangle >> 1n) | (triangle >> 2n));
        }
        // Rule 30 is permutive in the leftmost ancestor at each step.
        const west = (triangle & 1n) ^ expected;
        const mass = previousMass + east + Number(west);
        if (mass <= cap) {
          multiplicities[mass]++;
          next.push(((initial | west) << 6n) | BigInt(mass));
        }
      }
    }
    histograms.push(multiplicities);
    if (next.length === 0) return histograms;
    states = next;
  }
  throw new Error("The horizon limit was exhausted.");
}

const budget = Number(process.argv[2] ?? 18);
const cutoff = Number(process.argv[3] ?? 70);
assert(Number.isInteger(budget) && 0 <= budget && budget < 64);
assert(Number.isInteger(cutoff) && cutoff > 0);
const occupied = searchByBlackSites(budget, cutoff);
const histograms = inverseFrontiers(budget, cutoff);
const frontiers = occupied.map((row, m) => {
  const counts = [];
  for (const histogram of histograms) {
    const count = histogram.slice(0, m + 1).reduce((a, b) => a + b, 0);
    counts.push(count);
    if (count === 0) break;
  }
  const largest = Math.max(...occupied.slice(0, m + 1).map(item => item.first_empty));
  assert.equal(counts.at(-1), 0);
  assert.equal(counts.length, largest);
  return {budget: m, first_empty: counts.length, counts};
});
console.log(JSON.stringify({occupied, frontiers}, null, 2));
