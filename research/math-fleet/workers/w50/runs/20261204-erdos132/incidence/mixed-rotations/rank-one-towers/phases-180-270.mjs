import fs from 'node:fs';
import { cyclotomic } from '../../../certificates/rotation-divisibility/integral-diameter/triangle-census/cyclotomic.mjs';
import { towerPhaseSieve } from './phase-sieve.mjs';
const cuts=JSON.parse(fs.readFileSync(new URL('./cutoffs.json', import.meta.url),'utf8'));
console.log(JSON.stringify([180,270].map(m=>towerPhaseSieve(m,cuts.models.find(x=>x.m===m).feasible,cyclotomic)), null, 2));
