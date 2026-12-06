import assert from 'node:assert/strict';
import { readFile } from 'node:fs/promises';
import { tables, run, censusGroup } from './twist-pool.mjs';

const read = async name => JSON.parse(await readFile(new URL(name,import.meta.url),'utf8'));
const [spec, box] = await Promise.all([read('twist-inputs.json'),read('five-shape-box.json')]);
const mode=process.argv[2] || 'box';
if(mode==='box'){
 const local=tables();
 for(const [i,s] of spec.shapes.entries()){
  const actual=run(s.p,s.q,0,50000,262144,local);
  assert.deepEqual(actual,box[i].result);
  console.log(s.abc.join(','),actual.models,actual.squareIncidences);
 }
}else if(mode==='groups'){
 for(const [i,s] of spec.seedShapes.entries())console.log(JSON.stringify(censusGroup(s,i===0?10000000:50000)));
}else if(mode==='reflected'){
 const local=tables();
 for(const s of spec.seedShapes)console.log(JSON.stringify({p:s.q-s.p,q:s.q,result:run(s.q-s.p,s.q,0,50000,262144,local)}));
}else throw Error('Expected box, groups, or reflected');
