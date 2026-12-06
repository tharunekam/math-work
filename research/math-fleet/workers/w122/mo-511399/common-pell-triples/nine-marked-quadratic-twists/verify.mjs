import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {checkTwist} from './twist-certificate.mjs';
const read=name=>JSON.parse(readFileSync(new URL(name,import.meta.url),'utf8'));
const seed=read('../all-five-twist-pools/twist-inputs.json'),expected=seed.seedShapes.filter(z=>seed.shapes.some(a=>a.p===z.p&&a.q===z.q)).flatMap(z=>Object.keys(z.extra).filter(d=>d!==z.native).map(d=>[z.p,z.q,Number(d)]));
const recs=read('classes.json');assert.deepEqual(recs.map(z=>[...z.shape,z.d]),expected);
let num=0;for(const r of recs){checkTwist(r,read('log-'+r.d+'.json'));for(const m of r.models.models){assert.equal(m.marks.length,1);num++;}}
assert.equal(num,10);console.log(JSON.stringify({completeClasses:recs.length,primitiveTriples:num,maxMarks:1}));
