/** Enumerate the 41-site half independently of the 45-site census. */
import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
import {exactCap23} from '../boundary/raw_split.mjs';

function census() {
  const length = 41;
  const cut = 21;
  const capacity = exactCap23();
  const rows = Array.from({length}, () => []);
  for (let j = 0; j < length; j++) {
    for (let d = 1; j - 2*d >= 0 && j + d < length; d++) {
      let front = 0;
      let back = 0;
      for (const p of [j - 2*d, j - d]) {
        if (p < cut) front |= 1 << p;
        else back |= 1 << (p - cut);
      }
      const last = j + d;
      rows[j].push([front, back, last < cut ? 1 << last : 0,
                    last >= cut ? 1 << (last - cut) : 0]);
    }
  }
  const words = [];
  let nodes = 0;
  function visit(left, right, openL, openR, sizeL, sizeR) {
    nodes++;
    const roomL = Math.min(capacity[openL], capacity[left | openL] - sizeL);
    const roomR = Math.min(capacity[openR], capacity[right | openR] - sizeR);
    if (sizeL + sizeR + roomL + roomR < 21) return;
    if (!(openL | openR)) {
      const word = left + right * 2**cut;
      const bits = BigInt(word);
      for (let d = 1n; 3n*d < BigInt(length); d++) {
        assert.equal(bits & (bits >> d) & (bits >> (2n*d)) & (bits >> (3n*d)), 0n);
      }
      words.push([word, sizeL + sizeR]);
      return;
    }
    const lowBit = openL & -openL;
    const highBit = lowBit ? 0 : openR & -openR;
    const site = 31 - Math.clz32(lowBit || highBit) + (lowBit ? 0 : cut);
    let remainingL = openL ^ lowBit;
    let remainingR = openR ^ highBit;
    visit(left, right, remainingL, remainingR, sizeL, sizeR);
    for (const [l, r, banL, banR] of rows[site]) {
      if ((left & l) === l && (right & r) === r) {
        remainingL &= ~banL;
        remainingR &= ~banR;
      }
    }
    visit(left | lowBit, right | highBit, remainingL, remainingR,
          sizeL + Number(Boolean(lowBit)), sizeR + Number(Boolean(highBit)));
  }
  visit(0, 0, 2**cut - 1, 2**(length - cut) - 1, 0, 0);
  words.sort((a, b) => a[0] - b[0]);
  const binary = Buffer.alloc(8 * words.length);
  words.forEach(([word], i) => binary.writeBigUInt64LE(BigInt(word), 8*i));
  const sha = createHash('sha256').update(binary).digest('hex');
  assert.equal(sha, 'a9e8fcfab21aa189488ba5df3247dc429f618416c1588a3d41ebce2a5a59a64b');
  return {width: length, minimum_population: 21, nodes, leaves: words.length,
    population21: words.filter(w => w[1] === 21).length,
    population22: words.filter(w => w[1] === 22).length,
    other: words.filter(w => w[1] > 22).length, words_uint64le_sha256: sha};
}
console.log(JSON.stringify(census()));
