// Classify each original model by an explicit five-color witness or by a
// checked thirteen-color catalogue row. The ordered output uses five bytes
// per input (little endian). Negative sentinels are outside the color range.
import { createReadStream, createWriteStream, readFileSync, writeFileSync } from 'node:fs';
import { createInterface } from 'node:readline';
import { createHash } from 'node:crypto';
import { once } from 'node:events';
import { finished } from 'node:stream/promises';
import assert from 'node:assert/strict';

const [input, bank, destination, level] = process.argv.slice(2);
const rank = Number(level);
assert([10, 11].includes(rank));
const key = rows => rows.slice().sort((a,b) => a-b).join(',');
const known = new Map();
for (const line of readFileSync(bank, 'utf8').trim().split('\n')) {
  const rows = line.trim().split(/\s+/).map(Number);
  assert.equal(rows.length, rank);
  assert(!known.has(key(rows)));
  known.set(key(rows), known.size);
}
const seen = new Set();
const pop = new Uint8Array(1 << 13);
for (let n = 1; n < pop.length; n++) pop[n] = 1 + pop[n & (n-1)];

function fiveColors(rows) {
  const adjacent = rows.map((m,i) => rows.reduce((a,q,j) =>
    i !== j && (m & q) ? a | (1 << j) : a, 0));
  const colors = Array(rank).fill(-1);
  function search(pending, used) {
    if (!pending) return true;
    let best = -1, highest = -1, forbidden = 0;
    for (let i = 0; i < rank; i++) {
      if (!(pending & (1 << i))) continue;
      let mask = 0;
      for (let neighbors = adjacent[i] & ~pending; neighbors; neighbors &= neighbors-1) {
        const j = 31 - Math.clz32(neighbors & -neighbors);
        mask |= 1 << colors[j];
      }
      if (mask === 31) return false;
      const score = 16 * pop[mask] + pop[adjacent[i] & pending];
      if (score > highest) [best,highest,forbidden] = [i,score,mask];
    }
    for (let c = 0; c < Math.min(5, used+1); c++) {
      if (forbidden & (1 << c)) continue;
      colors[best] = c;
      if (search(pending ^ (1 << best), Math.max(used, c+1))) return true;
    }
    colors[best] = -1;
    return false;
  }
  if (!search((1 << rank)-1,0)) return null;
  const unions = Array(5).fill(0);
  let packed = 0;
  for (const [i,c] of colors.entries()) {
    assert(c >= 0 && c < 5);
    assert.equal(unions[c] & rows[i], 0);
    unions[c] |= rows[i];
    packed += c * 8**i;
  }
  return packed;
}

const statistics = {rank,models:0,smaller_support:0,five_colorable:0,checked_bank:0};
const tape = createWriteStream(destination);
const digest = createHash('sha256');
const records = createHash('sha256');
const sentinel = 2**39;
let buffer = Buffer.alloc(5*4096), used = 0;
for await (const line of createInterface({input:createReadStream(input),crlfDelay:Infinity})) {
  records.update(line+'\n');
  const rows = JSON.parse(line);
  assert.equal(rows.length, rank);
  assert(rows.every(m => Number.isInteger(m) && m > 0 && m < 4096));
  const support = rows.reduce((a,m) => a | m, 0);
  let code;
  if (support !== 4095) {
    assert(pop[support] < 12);
    statistics.smaller_support++;
    code = sentinel;
  } else {
    const canonical = key(rows);
    if (known.has(canonical)) {
      assert(!seen.has(canonical));
      seen.add(canonical);
      statistics.checked_bank++;
      code = sentinel+1+known.get(canonical);
    } else {
      code = fiveColors(rows);
      assert(code !== null, 'uncovered original family '+canonical);
      statistics.five_colorable++;
    }
  }
  statistics.models++;
  buffer.writeUIntLE(code, used, 5);
  used += 5;
  if (used === buffer.length) {
    digest.update(buffer);
    if (!tape.write(buffer)) await once(tape, 'drain');
    buffer = Buffer.alloc(5*4096);
    used = 0;
  }
}
const tail=buffer.subarray(0,used);
digest.update(tail);
tape.end(tail);
await finished(tape);
assert.equal(seen.size, known.size);
statistics.model_stream_sha256 = records.digest('hex');
statistics.bank_sha256 = createHash('sha256').update(readFileSync(bank)).digest('hex');
statistics.witness_tape_sha256 = digest.digest('hex');
writeFileSync(destination+'.json',JSON.stringify(statistics,null,2)+'\n');
console.log(statistics);
