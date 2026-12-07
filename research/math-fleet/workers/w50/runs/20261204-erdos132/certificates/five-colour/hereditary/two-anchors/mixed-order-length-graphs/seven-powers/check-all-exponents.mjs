import {readFileSync} from 'node:fs';
import {deepStrictEqual} from 'node:assert';
import {auditNil} from './nilpotent-fans.mjs';
const rows=auditNil().map(({example,...r})=>r);
if(rows.length!==147||rows.some(r=>r.accepts))throw Error("bad primitive fan");
deepStrictEqual(rows,JSON.parse(readFileSync(new URL('all-exponents-seven.json',import.meta.url),'utf8')));
console.log(JSON.stringify({pins:147,possibleDirectedAssignments:147*21**3,primitiveSurvivors:0}));
