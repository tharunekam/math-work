import {readFileSync} from 'node:fs';
import {deepStrictEqual} from 'node:assert';
import {cusp} from './exact-ring.mjs';
const rows=cusp();
deepStrictEqual(rows,JSON.parse(readFileSync(new URL('phase-witnesses.json',import.meta.url),'utf8')));
if(rows.length!==12||rows.filter(r=>r.lengthAtMostOne).length!==8||rows.some(r=>r.norm!==1))throw Error('wrong signed table');
console.log(JSON.stringify(rows));
