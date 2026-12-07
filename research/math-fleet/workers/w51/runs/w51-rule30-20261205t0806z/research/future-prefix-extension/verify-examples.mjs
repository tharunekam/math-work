import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { readFileSync } from "node:fs";

const cases = JSON.parse(readFileSync(new URL("./extended-examples.json", import.meta.url), "utf8"));

function verify(example) {
  const { period, start, horizon, finiteSeedHex, firstWitnessDigest } = example;
  const seed = BigInt("0x" + finiteSeedHex);
  const words = 1 << period;
  const stop = start + horizon;
  const times = new Int32Array(words);
  times.fill(-1);
  let updates = 0;

  for (let base = 0; base < words; base += 32) {
    const inputs = new Int32Array(period);
    for (let r = 0; r < period; r++) {
      for (let j = 0; j < 32 && base + j < words; j++) {
        inputs[r] |= (((base + j) >>> r) & 1) << j;
      }
    }
    const cells = new Int32Array(stop);
    for (let j = 0; j < stop; j++) cells[j] = -Number((seed >> BigInt(j)) & 1n);
    let outstanding = -1;
    for (let time = 0; time < stop; time++) {
      if (time >= start) {
        let found = outstanding & inputs[time % period] & ~(cells[0] ^ inputs[(time + 1) % period]);
        outstanding &= ~found;
        while (found) {
          const j = 31 - Math.clz32(found & -found);
          if (base + j < words) times[base + j] = time;
          found &= found - 1;
        }
      }
      let east = inputs[time % period];
      for (let j = 0; j < stop - time - 1; j++) {
        const center = cells[j];
        cells[j] = cells[j + 1] ^ (center | east);
        east = center;
        updates++;
      }
    }
  }

  const witnesses = Array.from(times).slice(1);
  assert(witnesses.every(t => start <= t && t < stop));
  const actual = createHash("sha256").update(JSON.stringify(witnesses)).digest("hex");
  assert.equal(actual, firstWitnessDigest);
  return { period, nonzeroWords: witnesses.length, packedCellUpdates: updates, firstWitnessDigest: actual };
}

console.log(JSON.stringify(cases.map(verify), null, 2));
