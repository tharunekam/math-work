import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {emitIntegral} from '../integral/emit.mjs';
const read=p=>readFileSync(new URL(p,import.meta.url),'utf8');
const p=JSON.parse(read('certificate.json')),expected=JSON.parse(read('receipt.json'));
const result=emitIntegral(read('../../crossing-residuals21.tsv'),p);
assert.deepEqual(result.checked,expected.row_checks);
assert.equal(result.lean.length,expected.ground_lean_characters);
console.log(JSON.stringify({lower:p.target,leaves:result.checked.length,nodes:Object.keys(p.tree).length,minimum_excess:Math.min(...result.checked.map(z=>z.excess))}));
