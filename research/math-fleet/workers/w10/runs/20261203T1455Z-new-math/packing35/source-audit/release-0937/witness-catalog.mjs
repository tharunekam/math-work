import fs from 'node:fs';
import assert from 'node:assert/strict';
import {cover} from './corner-physical.mjs';

const array=JSON.parse(fs.readFileSync(new URL('projections-17.json',import.meta.url),'utf8'));
const records=[];
for (const pattern of array) {
  const coordinates=pattern.map(h=>[h%64, Math.floor(h/64)]);
  const result=cover({width:17,height:17,maxHoles:pattern.length,forced:coordinates});
  assert.equal(result.status,'sat');
  records.push([pattern,result.solution.tiles]);
}
fs.writeFileSync(new URL('local-controls.json',import.meta.url),JSON.stringify(records)+'\n');
console.log(records.length,'coordinate controls obtained.');
