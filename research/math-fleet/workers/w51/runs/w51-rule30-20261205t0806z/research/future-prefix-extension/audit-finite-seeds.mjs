import assert from "node:assert/strict";

const width = 12;
const seedCount = 2 ** width;
const periods = [1, 2, 3, 4, 5, 6, 7, 8, 9];

function census(period) {
  const blocks = Math.ceil(120 / period);
  const horizon = blocks * period;
  const unions = Array.from({ length: blocks + 1 }, () => new Int32Array(seedCount / 32));
  const wordCount = 1 << period;
  let updates = 0;
  let worst = -1;
  let extremizers = 0;
  let example = null;
  for (let base = 0; base < seedCount; base += 32) {
    const initial = new Int32Array(horizon);
    for (let j = 0; j < width; j++) {
      for (let lane = 0; lane < 32; lane++) initial[j] |= (((base + lane) >>> j) & 1) << lane;
    }
    const group = base / 32;
    unions[0][group] = -1;
    for (let word = 1; word < wordCount; word++) {
      const cells = initial.slice();
      let live = -1;
      for (let t = 0; t < horizon && live !== 0; t++) {
        const black = (word >>> (t % period)) & 1;
        const later = (word >>> ((t + 1) % period)) & 1;
        if (black) {
          const previous = live;
          live &= later ? ~cells[0] : cells[0];
          let hits = previous & ~live;
          if (hits && t >= worst) {
            if (t > worst) {
              worst = t;
              extremizers = 0;
              const lane = 31 - Math.clz32(hits & -hits);
              example = { seed: base + lane, word, firstWitness: t };
            }
            while (hits) {
              extremizers++;
              hits &= hits - 1;
            }
          }
        }
        if ((t + 1) % period === 0) unions[(t + 1) / period][group] |= live;
        let east = -black;
        for (let j = 0; j < horizon - t - 1; j++) {
          const center = cells[j];
          cells[j] = cells[j + 1] ^ (center | east);
          east = center;
          updates++;
        }
      }
    }
  }

  const candidates = new Uint32Array(blocks + 1);
  const P = BigInt(period);
  const constant = P * 3n ** (P - 1n);
  let intervalChecks = 0;
  let worstScaledNumerator = 0;
  for (let n = 1; n <= seedCount; n++) {
    const seed = n - 1;
    for (let m = 0; m <= blocks; m++) {
      if ((unions[m][seed >>> 5] >>> (seed & 31)) & 1) candidates[m]++;
      if (n <= 2 ** (m * period)) {
        const x = 2n ** BigInt(m);
        assert(x ** P + BigInt(candidates[m]) <= (x + 1n) ** P);
        intervalChecks++;
      }
    }
    const k = Math.floor(Math.floor(Math.log2(n)) / period);
    const selected = candidates[k + 1];
    assert(BigInt(selected) ** P <= constant ** P * BigInt(n) ** (P - 1n));
    worstScaledNumerator = Math.max(worstScaledNumerator, selected);
  }
  assert.equal(candidates[blocks], 0);
  return {
    period, seedCount, nonzeroWords: wordCount - 1, horizon, dyadicIntervalsChecked: seedCount,
    finiteWindowBoundsChecked: intervalChecks, largestSelectedWindowCandidateCount: worstScaledNumerator,
    candidatesAfterFinalHorizon: candidates[blocks], finiteCandidatesByPeriod: Array.from(candidates),
    maximalFirstWitness: worst, extremizingWordSeedPairs: extremizers, extremalExample: example,
    packedPhysicalCellUpdates: updates,
  };
}

console.log(JSON.stringify(periods.map(census), null, 2));
