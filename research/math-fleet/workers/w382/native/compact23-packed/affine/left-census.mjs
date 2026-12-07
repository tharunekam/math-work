import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {resolve} from 'node:path';
import {pathToFileURL} from 'node:url';
const source=process.argv[2]?pathToFileURL(resolve(process.argv[2])):new URL('../../../census/catalogue_search.mjs',import.meta.url);
const {maskCapacities,checkMaskCapacities,boundedCensus}=await import(source);
const read=s=>readFileSync(new URL(s,import.meta.url),'utf8');
const manifest=JSON.parse(read('manifest.json'));
const words=read('rows.tsv').trimEnd().split('\n').map(l=>Number(l.split('\t')[0])).sort((a,b)=>a-b);
for(const expected of manifest.left_half_enumerations){
  const {width,offsets,...receipt}=expected,table=maskCapacities(width);
  checkMaskCapacities(width,table);
  const actual=[];
  const result=boundedCensus(45,23,manifest.capacities,4,w=>actual.push(w),{width,offsets,table});
  assert.deepEqual(actual.sort((a,b)=>a-b),words);assert.deepEqual(result,receipt);
  console.log('W382_COMPLETE_DENSE_HALF_CENSUS',JSON.stringify(expected));
}
