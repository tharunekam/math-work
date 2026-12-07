'use strict';

const assert = require('node:assert/strict');

function directReplay(limit, rank) {
  const lag = 2 ** rank;
  let candidates = [1];
  const layers = [];
  const finalWords = [];
  for (let width = 1; width <= limit; width++) {
    const mask = 2 ** width - 1;
    const surviving = [];
    const parts = [];
    let common = 2;
    let maxPeriod = 0;
    let totalTicks = 0;
    for (const word of candidates) {
      let a = 0;
      let b = word;
      let period = 0;
      const zeros = new Set();
      do {
        if (a === 0) zeros.add(period);
        a ^= ((a | b) << 1) & mask;
        b ^= (a | (b << 1)) & mask;
        period++;
      } while (a !== 0 || (b >>> 0) !== word);
      assert.equal(period & (period - 1), 0);
      totalTicks += period;
      maxPeriod = Math.max(maxPeriod, period);
      const modulus = Math.max(2, period / lag);
      const units = [];
      for (let unit = 1; unit < modulus; unit += 2) {
        if (zeros.has((lag * unit) % period) && zeros.has((2 * lag * unit) % period)) units.push(unit);
      }
      if (units.length > 0) {
        surviving.push(word);
        parts.push({modulus, units});
        if (width === limit) finalWords.push({modulus, units, word});
        common = Math.max(common, modulus);
      }
    }
    const allowed = new Set();
    for (const {units, modulus} of parts) {
      for (const unit of units) {
        for (let lift = unit; lift < common; lift += modulus) allowed.add(lift);
      }
    }
    while (common > 2) {
      const half = common / 2;
      if (![...allowed].every(x => allowed.has((x + half) % common))) break;
      for (const x of allowed) if (x >= half) allowed.delete(x);
      common = half;
    }
    layers.push({
      width, words: surviving.length, modulus: common,
      units: [...allowed].sort((a, b) => a - b), maxPeriod, totalTicks
    });
    candidates = surviving.flatMap(word => [word, word + 2 ** width]);
  }
  return {layers, finalWords};
}

module.exports = {directReplay};
