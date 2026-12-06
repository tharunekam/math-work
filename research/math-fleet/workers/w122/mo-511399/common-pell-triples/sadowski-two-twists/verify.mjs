import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {checkTwist} from '../nine-marked-quadratic-twists/twist-certificate.mjs';
const read=n=>JSON.parse(readFileSync(new URL(n,import.meta.url),'utf8'));
const r=read('classes.json'),s=read('../all-five-twist-pools/twist-inputs.json').seedShapes.find(c=>c.p===46683&&c.q===48026);
assert.deepEqual(r.map(c=>String(c.d)),Object.keys(s.extra).filter(k=>k!==s.native));
for(const c of r){assert.deepEqual(c.shape,[s.p,s.q]);checkTwist(c,read('log-'+c.d+'.json'));assert.equal(c.models.models.length,1);assert.equal(c.models.models[0].marks.length,1);}
console.log(JSON.stringify(r.map(c=>c.models.models[0])));
