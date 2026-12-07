import {readFileSync} from 'node:fs';
import {deepStrictEqual} from 'node:assert';
import {cyclotomic} from '../../../certificates/rotation-divisibility/integral-diameter/triangle-census/cyclotomic.mjs';
import {runTower} from './chart.mjs';
const get=f=>JSON.parse(readFileSync(new URL(f,import.meta.url),'utf8'));
const out=runTower(get('./cutoffs.json').models.find(x=>x.m===300),get('./phases-300.json'),cyclotomic,()=>{},true);
deepStrictEqual(out,get('./chart-300.json'));
console.log(JSON.stringify(out.summary));
