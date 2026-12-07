import {simpleArm} from '../ternary-triangles/uniform/first-arm.mjs';
import {twoLegTerms} from '../ternary-triangles/uniform/two-legs.mjs';
import {supports} from './support-determinants.mjs';
import {deepStrictEqual} from 'node:assert';
import {readFileSync} from 'node:fs';
const data=[supports(simpleArm(0,0,0,0,2)),...[[1,0],[1,2],[2,0],[2,2]].map(([i,j])=>supports(twoLegTerms(0,0,i,j,0)))];
deepStrictEqual(data,JSON.parse(readFileSync(new URL('support-spectra.json',import.meta.url),'utf8')));
console.log(JSON.stringify(data));
