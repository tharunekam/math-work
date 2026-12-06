/** Check every 22-bit optimum, all immediate inclusions, and the input corpus incidences. */
import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
import {readFileSync} from 'node:fs';
import {physicalWords} from '../census/physical_words.mjs';
import {exactCap23} from './raw_split.mjs';
import {numericTriple} from './prefix_maxima.mjs';
import {boundaryTariffs, optimalCover} from './masked_partition_prices.mjs';

const read = p => readFileSync(new URL(p,import.meta.url));
const root='matrix/central-compatibility/';
const record=JSON.parse(read(root+'maximal-masked-partitions.json'));
const ranks=JSON.parse(read('../census/maxima-through-45.json')).caps;
const small=exactCap23().subarray(0,2**20);
const result=boundaryTariffs(small,ranks);
const hash=bytes => createHash('sha256').update(bytes).digest('hex');
assert.equal(hash(result.prices),record.prices_sha256);
assert.equal(result.edges,record.immediate_inclusions);
assert.deepEqual(result.hist,record.histogram);
const templates=[],index=new Map(),table=[];
for (const k of [18,19]) for (const a of result.maximal[k]) {
  const parts=optimalCover(a,true,small,ranks), key=parts.join(',');
  assert.equal(optimalCover(a,false,small,ranks),k);
  if (!index.has(key)) {index.set(key,templates.length);templates.push(parts);}
  table.push([k,a,index.get(key)].join('\t'));
}
const bytes=Buffer.from(table.join('\n')+'\n');
assert.deepEqual(bytes,read(root+'maximal-masked-partitions.tsv'));
assert.equal(hash(bytes),record.assignment_sha256);
assert.deepEqual(templates,record.templates);
const plan=JSON.parse(read('pruned-projections.json')), ban=numericTriple();
for (const pop of [21,22]) {
  const old=new Uint8Array(2**22);
  for(const row of plan[pop]) old[row.early]=1;
  for(let b=1;b<old.length;b*=2) for(let j=0;j<old.length;j+=2*b) {
    for(let i=j;i<j+b;i++) old[i] |= old[i+b];
  }
  const counts=[0,0,0,0];
  physicalWords(pop,w=>{
    const mask=(2**22-1)^ban(w);
    counts[old[mask]+2*Number(result.prices[mask]<=40-pop)]++;
  });
  assert.deepEqual(counts,record.physical_union_with_512[pop].counters);
}
console.log(JSON.stringify({prices:result.prices.length,inclusions:result.edges,maximal:table.length,
  templates:templates.length,physical_counts:record.physical_union_with_512}));
