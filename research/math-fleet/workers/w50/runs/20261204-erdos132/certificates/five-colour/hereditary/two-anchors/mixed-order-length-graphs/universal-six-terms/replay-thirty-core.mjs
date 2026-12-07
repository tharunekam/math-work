import {deepStrictEqual} from 'node:assert';
import {readFileSync} from 'node:fs';
import {candidates} from './outer-thirty.mjs';
import {thirtyCore} from './inner-thirty.mjs';
const result={outer:candidates(),inner:thirtyCore()};
deepStrictEqual(result,JSON.parse(readFileSync(new URL('thirty-core-receipt.json',import.meta.url),'utf8')));
console.log(JSON.stringify({outsideTested:result.outer.checked,outsideSurviving:result.outer.charts.flatMap(c=>c.passed).length,innerSurvivors:result.inner.flatMap(c=>c.accepted)}));
