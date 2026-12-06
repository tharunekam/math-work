import fs from 'node:fs';
import {join} from 'node:path';
import {createHash} from 'node:crypto';
import assert from 'node:assert/strict';
import {solveOriginClass as solve} from './origin-class-tools.mjs';
const cert=JSON.parse(fs.readFileSync(new URL('all-origins-rank-three.json',import.meta.url)));
if(!process.argv[2])throw Error('Pass the pinned ecdata checkout');
const rows=[];
for(const [file,digest] of cert.gens){const b=fs.readFileSync(join(process.argv[2],'allgens',file));assert.equal(createHash('sha1').update('blob '+b.length+'\0').update(b).digest('hex'),digest);for(const s of b.toString('ascii').trimEnd().split('\n'))if(/\] 3 \[2,/.test(s))rows.push(s);}
assert.deepEqual(rows,cert.cases.map(c=>c.line));for(let j=0;j<rows.length;j++)assert.deepEqual(solve(rows[j]),cert.cases[j]);
console.log('Verified every rational chart on all twenty rank-three split curves.');
