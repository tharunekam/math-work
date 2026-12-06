/** Reconstruct every word of all sixteen central-prefix classes from the original
 * population-21 census and exclude every compatible twenty-point left selection. */
import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {physicalWords} from '../census/physical_words.mjs';
import {exactCap23} from './raw_split.mjs';
import {matrixColumns} from './matrix_cover.mjs';
import {implicitMatrix} from './implicit_matrix.mjs';

const plan=JSON.parse(readFileSync(new URL('matrix/rank20-central-classes.json',import.meta.url)));
const chosen=JSON.parse(readFileSync(new URL('matrix/rank20-class1461.json',import.meta.url)));
const groups=new Map(plan.classes.map(row=>[row.key,[]]));
let total=0;
physicalWords(21,word=>{
  total++;
  groups.get(word%4096)?.push(word);
});
assert.equal(total,8281508);
const caps=exactCap23();
for(const row of plan.classes){
  const words=groups.get(row.key);
  assert.equal(words.length,row.words);
  assert.equal(words[0],row.first);
  assert.equal(words.at(-1),row.last);
  const report=implicitMatrix(20,matrixColumns(words),caps,20);
  assert.equal(report.nodes,row.nodes);
  if(row.key===1461){
    assert.deepEqual(words,chosen.words);
    assert.deepEqual(report,chosen.report);
  }
  console.log(JSON.stringify({prefix:row.key,words:words.length,nodes:report.nodes}));
}
