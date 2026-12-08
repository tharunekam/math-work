import assert from 'node:assert/strict';
import { createHash } from 'node:crypto';
import { readFileSync } from 'node:fs';

const directory = new URL('.', import.meta.url);
const catalogueBlob = 'd44cfcbffc5e2fd41105da273f0536e35b4c4b82';
const cataloguePath = 'research/lefttosolve/Erdos687.erdos_687.parts.i/rank-maximizer-census/physical-starts.json';
const catalogueURL = 'https://raw.githubusercontent.com/tharunekam/math-work/9adbf4bfece3990cd1b3464dcc2078ed9df430db/' + cataloguePath;
const catalogueBytes = process.argv[2] ? readFileSync(process.argv[2]) : Buffer.from(await (async () => {
  const response = await fetch(catalogueURL);
  if (!response.ok) throw Error('Cannot read the frozen gap catalogue: ' + response.status);
  return response.arrayBuffer();
})());
const hash = createHash('sha1').update('blob ' + catalogueBytes.length + '\0').update(catalogueBytes).digest('hex');
assert.equal(hash, catalogueBlob);
const catalogue = JSON.parse(catalogueBytes);
const family = JSON.parse(readFileSync(new URL('four-large-prime-family.json', directory)));
const expected = JSON.parse(readFileSync(new URL('nested-gap-edits.json', directory)));
const modulo = (x, p) => (x % p + p) % p;
const prime = n => n >= 2 && !Array.from({length:Math.floor(Math.sqrt(n))-1}, (_,i) => i+2).some(d => n%d === 0);
const small = family.ordinary_rows.filter(([p]) => p > 2 && p < 307);
const markers = family.half_remaining.map(h => 2*h);
const potentiallySharedLarge = new Set(Array.from({length:388-307+1}, (_,i)=>307+i).filter(prime));

function matchHoles(neighbors, i = 0, used = new Set()) {
  if (i === neighbors.length) return 0;
  let high = matchHoles(neighbors, i+1, used);
  for (const row of neighbors[i]) {
    if (used.has(row)) continue;
    used.add(row);
    high = Math.max(high, 1+matchHoles(neighbors, i+1, used));
    used.delete(row);
  }
  return high;
}

function minimumEdits(rank, source, relax) {
  const best = [null,null];
  const windowCount = 616 - source.gap + 1;
  for (const [index, {fixed, holes}] of source.cylinders.entries()) {
    assert.equal(fixed.length + holes.length, rank);
    const old = new Map(fixed);
    const uncovered = Array.from({length:source.gap+1}, (_,h)=>h)
      .filter(h=>fixed.every(([p,start])=>modulo(h+start,p)!==0));
    assert.deepEqual(uncovered,[0,...holes,source.gap]);
    for (const reflected of [false,true]) {
      for (let offset=0; offset<windowCount; offset++) {
        const same = [];
        const neighbors = holes.map(()=>[]);
        for (const [p,residue] of small) {
          const relative = modulo((reflected?616-residue:residue)-offset,p);
          if (old.has(p)) {
            if (modulo(-old.get(p),p)===relative) same.push(p);
          } else {
            holes.forEach((h,i)=>{if (h%p===relative) neighbors[i].push(p);});
          }
        }
        markers.forEach((marker,j)=>{
          const position = (reflected?616-marker:marker)-offset;
          holes.forEach((h,i)=>{
            const distance = Math.abs(position-h);
            assert.ok(distance<=388);
            if (distance===0 || (relax && potentiallySharedLarge.has(distance))) {
              neighbors[i].push('large-'+j);
            }
          });
        });
        const repairs = matchHoles(neighbors);
        const edits = rank-1-same.length-repairs;
        const parity = offset%2;
        if (best[parity]===null || edits < best[parity].edits) {
          best[parity]={edits,index,reflected,offset,same,neighbors,repairs};
        }
      }
    }
  }
  return best;
}

for (const [rankKey, source] of Object.entries(catalogue)) {
  const rank=Number(rankKey);
  const universal=minimumEdits(rank,source,false);
  const optimistic=minimumEdits(rank,source,true);
  assert.deepEqual(universal.map(x=>x.edits),optimistic.map(x=>x.edits));
  assert.deepEqual(universal,expected.minimum[rankKey]);
  console.log(rank,source.gap,...universal.map(x=>x.edits));
}
