import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {literalBad} from '../gluing.mjs';
import {weakCount} from '../formula.mjs';
import {inducedCensus} from './induced-census.mjs';
const read=p=>JSON.parse(readFileSync(new URL(p,import.meta.url),'utf8'));
const entries=read(process.argv[2]||'census.json');
for(const {url,result} of entries){
 const response=await fetch(url);if(!response.ok)throw Error('Reference source HTTP '+response.status);
 const table=(await response.text()).replace(/\s/g,'');assert.match(table,/^[01]+$/);
 assert.equal(table.length,result.n*(result.n-1)*(result.n-2)/6);
 assert.deepEqual(inducedCensus(result.n,table,result.cut,literalBad,weakCount),result);
 console.log(result.n,result.counts);
}
