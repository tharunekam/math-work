/** Rebuild the seven inclusion-minimal parity obstructions from actual 21-point half intervals. */
import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {physicalWords} from '../census/physical_words.mjs';
import {exactCap23} from './raw_split.mjs';
import {makeCoreOracle} from './check_sparse_cores.mjs';

const report=JSON.parse(readFileSync(new URL('matrix/parity-core-capacities.json',import.meta.url)));
const table=exactCap23().subarray(0,2**20);
const enough=makeCoreOracle(table,20,'parity'), lower=makeCoreOracle(table,19,'parity');
for(const item of report.examples) {
  let core=item.word, states=0;
  const base=enough(core);
  assert.equal(base.left,null);
  assert.equal(base.nodes,item.base);
  for(let j=0;j<45;j++) if(Math.floor(core/2**j)%2) {
    const smaller=enough(core-2**j);
    states+=smaller.nodes;
    if(smaller.left===null) core-=2**j;
  }
  assert.equal(states,item.minimization_states);
  assert.equal(core,item.core);
  assert.equal(enough(core).left,null);
  assert.equal(lower(core).left,item.attaining);
  const sites=Array.from({length:45},(_,j)=>j).filter(j=>Math.floor(core/2**j)%2);
  assert.deepEqual(sites,item.sites);
  assert.deepEqual(sites.map(j=>[j,enough(core-2**j).left]),item.necessity);
}
for(const population of [21,22]) {
  const hits=report.examples.map(()=>0);
  const halves=report.examples.map(({core})=>[core|0,Math.floor(core/2**32)]);
  let any=0, multiple=0;
  physicalWords(population,w=>{
    const lo=w|0,hi=Math.floor(w/2**32);
    let n=0;
    for(const [i,[a,b]] of halves.entries()) if((lo&a)===a && (hi&b)===b) {hits[i]++;n++;}
    if(n) any++;
    if(n>1) multiple++;
  });
  assert.deepEqual({any,multiple},report.coverage[population]);
  assert.deepEqual(hits,report.examples.map(r=>r['population'+population+'_supersets']));
}
console.log(JSON.stringify({cores:report.examples.length,coverage:report.coverage}));
