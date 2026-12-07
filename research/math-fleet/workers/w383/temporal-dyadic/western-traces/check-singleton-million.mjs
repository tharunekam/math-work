// The jth packed bit denotes the cell j−t at time t.
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";

function observedWindow(row, time) {
  const cropped = time >= 8 ? row >> BigInt(time - 8) : row << BigInt(8 - time);
  return Number(cropped & 511n);
}

const expected = JSON.parse(readFileSync(new URL("singleton-million.json", import.meta.url)));
const steps = expected[0].steps;
const newRecord = () => ({west: 0, center: 0, minimum: 0, start: 0, prefixWest: 0, prefixCenter: 0, maximum: -1});
const tracks = expected.map(({k, A}) => ({k, A, flips: newRecord(), pairs: newRecord()}));
let row = 1n, previous = observedWindow(row, 0);
for (let t = 0; t < steps; t++) {
  row = (row << 2n) ^ (row | (row << 1n));
  const next = observedWindow(row, t + 1);
  for (const {k, A, flips, pairs} of tracks) {
    for (const [track, west, center] of [
      [flips, ((previous ^ next) >>> (8 - k)) & 1, ((previous ^ next) >>> 8) & 1],
      [pairs, (previous >>> (8 - k)) & (previous >>> (7 - k)) & 1, (previous >>> 8) & (previous >>> 7) & 1],
    ]) {
      track.west += west;
      track.center += center;
      const sum = track.west - A * track.center;
      if (sum - track.minimum > track.maximum) {
        track.maximum = sum - track.minimum;
        track.witness = {a: track.start, N: t + 1 - track.start,
                         W: track.west - track.prefixWest, C: track.center - track.prefixCenter};
      }
      if (sum <= track.minimum) {
        track.start = t + 1;
        track.minimum = sum;
        track.prefixWest = track.west;
        track.prefixCenter = track.center;
      }
    }
  }
  previous = next;
}
for (let i = 0; i < tracks.length; i++) {
  const {k, A, flips, pairs} = tracks[i];
  assert.deepEqual({
    k, A, steps, flipMax: flips.maximum, flip: flips.witness,
    pairMax: pairs.maximum, pair: pairs.witness,
    totals: {westFlips: flips.west, centerFlips: flips.center,
             westPairs: pairs.west, centerPairs: pairs.center},
  }, expected[i]);
}
console.log("All 1,048,576 singleton updates and eight prefix totals agree.");
