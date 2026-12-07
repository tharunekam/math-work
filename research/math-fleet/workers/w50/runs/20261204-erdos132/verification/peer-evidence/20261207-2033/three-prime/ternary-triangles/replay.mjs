import {readFileSync} from 'node:fs';
import {deepStrictEqual} from 'node:assert';
import {triangleAudit} from './triangle-census.mjs';
for(const a of [2,3,4]){
 const result=triangleAudit(a),expected=JSON.parse(readFileSync(new URL('order'+result.conductor+'.json',import.meta.url),'utf8'));
 deepStrictEqual(result,expected);
 if(result.free.some(r=>r.survivors.length)||result.collars.some(r=>r.options.some(e=>e.interior||e.exterior.length)))throw Error('residual marked configuration');
 console.log(JSON.stringify({conductor:result.conductor,freeTriples:result.free.length,secondStepCount:result.collars.flatMap(r=>r.options).length}));
}
