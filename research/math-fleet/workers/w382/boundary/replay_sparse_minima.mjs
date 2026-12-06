/** Verify all irreducible right supports and their coverage in the complete physical census. */
import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {physicalWords} from '../census/physical_words.mjs';
import {exactCap23} from './raw_split.mjs';
import {makeCoreOracle, minimizeRight} from './check_sparse_cores.mjs';

function countCover(coreGroups, census) {
  const total=8281508, blocks=Math.ceil(total/32);
  const planes=Array.from({length:45},()=>new Uint32Array(blocks));
  let index=0;
  census(w=>{
    const flag=1<<(index%32),b=index>>>5;
    let left=w|0,right=Math.floor(w/2**32);
    for(;left;left&=left-1)planes[31-Math.clz32(left&-left)][b]|=flag;
    for(;right;right&=right-1)planes[63-Math.clz32(right&-right)][b]|=flag;
    index++;
  });
  if(index!==total)throw Error('census size');
  const pop=v=>{v-=(v>>>1)&0x55555555;v=(v&0x33333333)+((v>>>2)&0x33333333);return (((v+(v>>>4))&0x0f0f0f0f)*0x01010101)>>>24;};
  const union=new Uint32Array(blocks);
  return coreGroups.map(group=>{
    const own=new Uint32Array(blocks),rows=[];
    for(const core of group){
      const bits=[];for(let b=44;b>=0;b--)if(Math.floor(core/2**b)%2)bits.push(planes[b]);
      if(!bits.length)throw Error('empty core');
      let individual=0,fresh=0,net=0;
      for(let b=0;b<blocks;b++){
        let v=bits[0][b];
        for(let k=1;k<bits.length&&v;k++)v&=bits[k][b];
        if(v){individual+=pop(v);fresh+=pop(v&~own[b]);net+=pop(v&~union[b]);own[b]|=v;union[b]|=v;}
      }
      rows.push({core,individual,within_group_added:fresh,added_to_union:net});
    }
    return {rows,covered:own.reduce((s,v)=>s+pop(v),0),union:union.reduce((s,v)=>s+pop(v),0)};
  });
}

const read = name => JSON.parse(readFileSync(new URL(name,import.meta.url),'utf8'));
const original=read('matrix/sparse-central-cores.json').catalog;
const expected=read('matrix/sparse-core-minima/coverage.json');
const proofs=[];
const search=makeCoreOracle(exactCap23().subarray(0,2**20));
const positions=Array.from({length:45},(_,i)=>i);
for(let part=0;part<8;part++){
  const record=read('matrix/sparse-core-minima/part-'+String(part).padStart(2,'0')+'.json');
  assert.equal(record.first,proofs.length);
  for(const row of record.cores){
    const originalCore=original[row.index].core;
    assert.equal(row.index,proofs.length);
    assert.equal(row.original,originalCore);
    assert.deepEqual(row,{index:row.index,original:originalCore,...minimizeRight(originalCore,search,positions)});
    const kept=BigInt(row.core);
    const occupied=positions.filter(p=>kept&(1n<<BigInt(p)));
    assert.deepEqual(row.witnesses.map(w=>w.position),occupied);
    for(const {position,left} of row.witnesses){
      const full=BigInt(left)|((kept^(1n<<BigInt(position)))<<45n);
      assert.equal(left.toString(2).replaceAll('0','').length,20);
      for(let d=1n;3n*d<90n;d++)assert.equal(full&(full>>d)&(full>>(2n*d))&(full>>(3n*d)),0n);
    }
    proofs.push(row);
  }
  assert.equal(record.stop,proofs.length);
}
assert.equal(proofs.length,599);
const prior=read('direct/positive-first.json').cores;
for(const name of read('positive-bank/manifest.json')['21'])prior.push(...read('positive-bank/'+name).rows);
const reflected=prior.map(r=>parseInt(r.core.toString(2).padStart(45,'0').split('').reverse().join(''),2));
const cores=[...new Set(proofs.map(r=>r.core))];
const [base,complete]=countCover([reflected,cores],fn=>physicalWords(21,fn));
assert.equal(base.covered,expected.original_bank_after_reflection);
assert.equal(complete.covered,expected.covered_by_sparse_cores);
assert.equal(complete.union,expected.combined_coverage);
assert.equal(complete.union-base.union,expected.net_additional);
assert.deepEqual(complete.rows,expected.physical_per_core);
console.log(JSON.stringify({distinct:cores.length,original_words:8281508,covered:complete.covered,newly_covered:complete.union-base.union}));
