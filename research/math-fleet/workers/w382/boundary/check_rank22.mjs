/** Verify each rank on the original integer coordinates independently of the rank search. */
import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
import {readFileSync} from 'node:fs';
const here = name => readFileSync(new URL(name, import.meta.url));
const digest = bytes => createHash('sha256').update(bytes).digest('hex');
const record = JSON.parse(here('rank22.json'));
const rank = here('rank22.hex').toString('ascii').trim();
assert.match(rank, /^[0-9a-f]+$/);
assert.equal(rank.length, 2 * 2**record.sites.length);
const table = Buffer.from(rank, 'hex');
assert.equal(digest(table), record.rank_uint8_sha256);
const source = here('../census/population22.u64le');
assert.equal(digest(source), record.catalogue_uint64le_sha256);
assert.equal(source.length, 8 * record.catalogue_rows);

function checkRank() {
  for (let i = 0; i < table.length; i++) {
    for (let j = 0; j < record.sites.length; j++) {
      assert(table[i] <= table[i | 2**j]);
    }
  }
  const steps = record.sites.map(j => {
    const fourth = 45 + j;
    const out = [];
    for (let d = 1; fourth - 3*d >= 0; d++) {
      if (fourth - d < 45) out.push([fourth - 3*d, fourth - 2*d, fourth - d]);
    }
    return out;
  });
  const gaps = Array(record.counts_after_each_iteration.length + 1).fill(0);
  let last = -1;
  for (let i = 0; i < source.length; i += 8) {
    const w = Number(source.readBigUInt64LE(i));
    assert(last < w && w < 2**45);
    last = w;
    const occupied = Array.from({length:45}, (_,k) => Math.floor(w / 2**k) % 2);
    assert.equal(occupied.reduce((a,b) => a+b, 0), 22);
    let inside = 0, available = 0;
    for (let k = 0; k < record.sites.length; k++) {
      if (occupied[44 - record.sites[k]]) inside += 2**k;
      if (!steps[k].some(([a,b,c]) => occupied[a] && occupied[b] && occupied[c])) available += 2**k;
    }
    const gap = table[inside] - table[available];
    assert(gap > 0, 'rank does not rise on physical half ' + w);
    gaps[gap]++;
  }
  assert.deepEqual(gaps, record.strict_gap_histogram);
  return {catalogue_rows:record.catalogue_rows, monotone_edges:record.sites.length*table.length/2,
    strict_gap_histogram:gaps, rank_sha256:digest(table)};
}
console.log(JSON.stringify(checkRank()));
