import {readFileSync,writeFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
import assert from 'node:assert/strict';
import {numericTriple} from './prefix_maxima.mjs';

function bestPartition(mask,caps) {
  const bound=new Uint8Array(46), count=new Uint8Array(46), previous=new Uint8Array(46);
  const available=new Uint8Array(46);
  for(let j=1;j<=45;j++)available[j]=available[j-1]+(j>22?1:((mask>>>(j-1))&1));
  for(let j=1;j<=45;j++){
    let cost=46,pieces=46,from=0;
    for(let a=0;a<j;a++){
      const value=bound[a]+Math.min(caps[j-a],available[j]-available[a]),length=count[a]+1;
      if(value<cost||(value===cost&&length<pieces)){cost=value;pieces=length;from=a;}
    }
    bound[j]=cost;count[j]=pieces;previous[j]=from;
  }
  const cuts=[];
  for(let j=45;j>0;j=previous[j])cuts.push(j-previous[j]);
  cuts.reverse();return {bound:bound[45],pieces:cuts};
}
function partitionCoverage(words, population, caps, numericBan) {
  const memo=new Map(),group=new Map(),bounds={};
  const result=[];
  for(const w of words){
    const a=(2**22-1)^numericBan(w);
    let cut=memo.get(a);if(!cut){cut=bestPartition(a,caps);memo.set(a,cut);}
    bounds[cut.bound]=(bounds[cut.bound]||0)+1;
    if(cut.bound+population>40)continue;
    const name=cut.pieces.join(',');
    if(!group.has(name))group.set(name,group.size);
    result.push([w,group.get(name)]);
  }
  return {population,words:words.length,bounds,parts:Array.from(group.keys(),key=>key.split(',').map(Number)),records:result};
}

const source=readFileSync(new URL('../census/population22.u64le',import.meta.url));
assert.equal(createHash('sha256').update(source).digest('hex'),'cf25d3078d127dd9d089da067b4fa8ea7e65aacd9eed8bb18eb7717f230101f0');
const words=Array.from({length:source.length/8},(_,i)=>Number(source.readBigUInt64LE(8*i)));
const caps=JSON.parse(readFileSync(new URL('../census/maxima-through-45.json',import.meta.url))).caps;
const reference=JSON.parse(readFileSync(new URL('partition22.json',import.meta.url)));
const ban=numericTriple(),r=partitionCoverage(words,22,caps,ban);
assert.deepEqual(r.bounds,reference.histogram);
assert.deepEqual(r.parts,reference.partitions);
assert.equal(r.records.length,reference.covered);
const records=[],buf=Buffer.alloc(16),hash=createHash('sha256'),seen=new Set();
for(const [w,k] of r.records){
  const a=(2**22-1)^ban(w);
  const b=BigInt(w);let projected=0n;
  for(let d=1n;d<=22n;d++)projected|=(b<<d)&(b<<(2n*d))&(b<<(3n*d));
  assert.equal(Number(projected>>45n),ban(w));
  let start=0,total=0;
  for(const length of r.parts[k]){
    let available=0;
    for(let j=start;j<start+length;j++)available+=Number(j>=22||((a>>>j)&1));
    total+=Math.min(caps[length],available);start+=length;
  }
  assert.equal(start,45);assert(total<=18);
  buf.writeBigUInt64LE(BigInt(w));buf.writeBigUInt64LE(BigInt(k),8);hash.update(buf);
  records.push([w,a,k]);seen.add(a);
}
assert.equal(hash.digest('hex'),reference.assignment_sha256);
assert.equal(seen.size,reference.distinct_early_availability);
if(process.argv[2])writeFileSync(process.argv[2],records.map(r=>r.join(' ')).join('\n')+'\n');
console.log(JSON.stringify({count:records.length,availability:seen.size,partitions:r.parts.length}));
