import {readFileSync} from 'node:fs';
import {testFamilies} from '../uniform-thirteen/check.mjs';
for(const e of [274,275]){
  const words=readFileSync(new URL('../uniform-fifteen/ordinary'+e+'.txt',import.meta.url),'utf8').trim().split(/\s+/);
  const result=testFamilies(words,15,2*e+76);
  if(result.hits.length||result.nodes!==(e===274?12020:8))throw Error('parent bound');
  console.log(JSON.stringify(result));
}
