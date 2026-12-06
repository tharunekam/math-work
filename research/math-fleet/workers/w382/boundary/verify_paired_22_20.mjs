/** Enumerate the 20-point halves that can meet an original 22-point half. */
import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
import {physicalWords} from '../census/physical_words.mjs';
import {boundaryBank, compatibleCensus, coupled, crossCandidates, mixedProjection, orthogonalTree} from './pair_search.mjs';
import {exactCap23} from './raw_split.mjs';
const read = name => readFileSync(new URL(name,import.meta.url));
const digest = bytes => createHash('sha256').update(bytes).digest('hex');
const plan = JSON.parse(read('paired-22-20.json'));
const words = [];
physicalWords(22,w=>words.push(w));
assert.equal(words.length,plan.original_left_words);
const right = [];
const stats = compatibleCensus(words,20,exactCap23(),w=>right.push(w),{checkBan:true});
for (const k of ["nodes","missing_forward","missing_reverse","capacity","emitted"]) {
  assert.equal(stats[k],plan.forward_catalogue.stat[k]);
}
right.sort((a,b)=>a-b);
const leftBank=boundaryBank(words), rightBank=boundaryBank(right), active=coupled(leftBank,rightBank);
assert.deepEqual(active.trace,plan.coupled.trace);
const original=[];
const coverage=crossCandidates(leftBank,rightBank,active.a,active.b,(l,r)=>original.push([l,r]));
assert.equal(coverage.forward,plan.coupled.forward);
assert.equal(coverage.both,plan.coupled.both);
const order=(a,b)=>a[0]-b[0]||a[1]-b[1];
original.sort(order);

const tree=orthogonalTree(leftBank);
const filters=plan.mixed_projections.map(f=>mixedProjection(leftBank,...f.sites));
const independent=[];
for(let i=0;i<right.length;i++){
  if(filters.every(f=>f.passes(rightBank.end[i],rightBank.ban[i])))
    tree.query(rightBank.end[i],rightBank.ban[i],j=>independent.push([words[j],right[i]]));
}
independent.sort(order);
assert.deepEqual(independent,original);
const raw=read('paired-22-20.tsv');
assert.equal(digest(raw),plan.witnesses_sha256);
const certificates=raw.toString('ascii').trim().split('\n').map(l=>l.split(' ').map(Number));
assert.deepEqual(certificates.map(([l,r])=>[l,r]),original);
for(const [l,r,a,d] of certificates){
  assert(d>0 && a>=0 && a+d<45 && a+2*d>=45 && a+3*d<90);
  assert([0,1,2,3].every(k=>{
    const i=a+k*d;
    return i<45 ? Math.floor(l/2**i)%2===1 : Math.floor(r/2**(89-i))%2===1;
  }));
}
console.log(JSON.stringify({physical_candidates:stats.emitted,forward:coverage.forward,
  verified_pairs:coverage.both,independent_queries:tree.stats.queries,witness_digest:digest(raw)}));
