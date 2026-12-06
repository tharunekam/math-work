import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {localShapeSieve,screenOddLevels} from './local-shapes.mjs';
const receipt=JSON.parse(readFileSync(new URL('./residues.json',import.meta.url),'utf8'));
for(const record of receipt.levels){
  const calculated=localShapeSieve(record.config);
  assert.deepEqual(calculated,record);
  assert.ok(calculated.cases.every(row=>row.remaining===0));
}
const band=screenOddLevels(500001,1000000);
assert.deepEqual(band,receipt.range);
assert.equal(band.odd,band.exponent+band.single+band.common+band.modular+band.remain);
const control=localShapeSieve({conductor:15,r:3,s:5,variableTwo:false,optionalR:false});
assert.ok(control.cases.some(c=>c.rSlot===1&&c.sSlot===1&&c.largest===0&&c.remaining>0));
console.log(JSON.stringify({excluded:receipt.levels.map(r=>r.config.conductor),sixInputMinimum:500004,oddLevels:band}));
