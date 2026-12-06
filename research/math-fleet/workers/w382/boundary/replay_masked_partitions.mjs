/** Recompute every additional assignment using the original sorted half-interval corpus. */
import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
import {readFileSync} from 'node:fs';
import {physicalWords} from '../census/physical_words.mjs';
import {numericTriple} from './prefix_maxima.mjs';
import {exactCap23} from './raw_split.mjs';
import {prefixPrices} from './partition_prices.mjs';

const read = name => readFileSync(new URL(name, import.meta.url));
const folder = 'matrix/central-compatibility/';
const manifest = JSON.parse(read(folder+'masked-partitions.json'));
const capacities = JSON.parse(read('../census/maxima-through-45.json')).caps;
const small = exactCap23().subarray(0,2**20);
const oldPrices = prefixPrices(capacities);
const banned = numericTriple();
const powers = Array.from({length:46}, (_,i) => 2**i);

function cover(mask, recover) {
  const word = mask + (2**23-1)*2**22;
  const shifted = Uint32Array.from({length:45}, (_,i) => Math.floor(word / powers[i]));
  const cost = new Uint8Array(46), last = new Uint8Array(46), count = new Uint8Array(46);
  for (let end=1; end<=45; end++) {
    let best=46, fewest=46;
    for (let size=1; size<=end; size++) {
      const start=end-size;
      const price = size<=20 ? small[shifted[start] & (powers[size]-1)] : capacities[size];
      const trial = cost[start]+price, pieces = count[start]+1;
      if (trial < best || (trial===best && pieces<fewest)) {
        best=trial;
        fewest=pieces;
        last[end]=size;
      }
    }
    cost[end]=best;
    count[end]=fewest;
  }
  if (!recover) return cost[45];
  const parts=[];
  for (let end=45; end>0; end-=last[end]) parts.push(last[end]);
  return parts.reverse();
}

// Reverse each 45-site word before applying the first-half geometric convention.
const reverse15 = new Uint16Array(32768);
for (let n=1; n<32768; n++) reverse15[n]=(reverse15[n>>1]>>1)+((n&1)<<14);
function reflected(w) {
  return reverse15[w%32768]*2**30 + reverse15[Math.floor(w/32768)%32768]*32768
    + reverse15[Math.floor(w/2**30)];
}

const blocked = new Uint8Array(2**20);
for (const {core} of JSON.parse(read(folder+'20.json')).minimal) blocked[core]=1;
for (let bit=1; bit<blocked.length; bit*=2) {
  for (let base=0; base<blocked.length; base+=2*bit) {
    for (let i=base; i<base+bit; i++) blocked[i+bit] |= blocked[i];
  }
}
const dense = Uint8Array.from({length:4096}, (_,k) => Number(k.toString(2).replaceAll('0','').length>=7));
const cache=new Uint8Array(2**22), frequency=new Map();
const cells=Array(16).fill(0), histogram=Array(25).fill(0);
physicalWords(21, right => {
  const availability=(2**22-1) ^ banned(reflected(right));
  const price=cache[availability] || (cache[availability]=cover(availability,false));
  const old=oldPrices[availability]<=19, improved=price<=19;
  const cell=dense[right%4096] + 2*blocked[right%1048576] + 4*Number(old) + 8*Number(improved);
  cells[cell]++;
  histogram[price]++;
  if (improved && !old) frequency.set(availability,(frequency.get(availability) ?? 0)+1);
});
const rows=[], templates=[], index=new Map();
for (const mask of [...frequency.keys()].sort((a,b) => a-b)) {
  const parts=cover(mask,true), key=parts.join(',');
  if (!index.has(key)) {
    index.set(key,templates.length);
    templates.push(parts);
  }
  rows.push([mask,cache[mask],index.get(key),frequency.get(mask)].join('\t'));
}
const data=Buffer.from(rows.join('\n')+'\n');
assert.deepEqual(data,read(folder+'masked-partitions.tsv'));
assert.equal(createHash('sha256').update(data).digest('hex'),manifest.assignment_sha256);
assert.deepEqual(templates,manifest.templates);
assert.deepEqual(cells,manifest.cells);
assert.deepEqual(histogram,manifest.histogram);
assert.equal(cache.reduce((n,v)=>n+Number(v!==0),0),manifest.observed_availability_patterns);
console.log(JSON.stringify({patterns:rows.length,templates:templates.length,histogram,cells}));
