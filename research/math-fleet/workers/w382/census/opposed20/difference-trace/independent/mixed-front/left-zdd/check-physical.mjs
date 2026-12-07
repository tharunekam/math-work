import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
import assert from 'node:assert/strict';
import {unpackZDD} from './zdd.mjs';
import {physicalRange,localPhysical,residualSession} from './physical.mjs';
import {partitionUpper} from '../capacity23/policy.mjs';
/** Exact capacity upper bounds on masked contiguous blocks of width at most 20. */
export function capacities20(){
  const table=new Uint8Array(1<<20);
  for(let w=1;w<table.length;w++){
    let d=1,hits=0;
    for(;3*d<20;d++){hits=w&(w>>>d)&(w>>>(2*d))&(w>>>(3*d));if(hits)break;}
    if(!hits){table[w]=table[w&(w-1)]+1;continue;}
    const bit=hits&-hits;
    table[w]=Math.max(table[w^bit],table[w^(bit<<d)],table[w^(bit<<(2*d))],table[w^(bit<<(3*d))]);
  }
  return table;
}

const read=name=>readFileSync(new URL(name,import.meta.url)),meta=JSON.parse(read('manifest.json'));
const sha=b=>createHash('sha256').update(b).digest('hex');
const bytes=Buffer.concat(meta.parts.map(p=>{const b=read(p.file);assert.equal(b.length,p.bytes);assert.equal(sha(b),p.sha256);return b;}));
const tree=unpackZDD(meta,bit=>{const p=meta.levels[bit],b=bytes.subarray(p.offset,p.offset+p.bytes);assert.equal(sha(b),p.sha256);return b;});
const upper=partitionUpper(capacities20()),a=JSON.parse(read('physical-receipt.json')),r=JSON.parse(read('construction-receipt.json'));
assert.deepEqual(localPhysical(tree),a.local_ap);const session=residualSession(tree,upper,r.memo_limit);
assert.equal(a.ranges.length,64);assert.equal(r.ranges.length,64);
for(let i=0;i<64;i++){const lo=i*65536,hi=lo+65536;
 assert.deepEqual(physicalRange(lo,hi,upper,tree),a.ranges[i]);assert.deepEqual(session.range(lo,hi),r.ranges[i]);}
assert.deepEqual(session.stats,r.stats);console.log(JSON.stringify({physical:a.counts,zdd:r.stats}));
