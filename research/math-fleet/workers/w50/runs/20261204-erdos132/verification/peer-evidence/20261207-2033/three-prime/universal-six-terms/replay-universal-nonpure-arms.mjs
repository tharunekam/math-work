import fs from 'node:fs';
import {censusArms} from './universal-nonpure-arms.mjs';
const out=censusArms(0,303);const totals={};for(const k of ['pins','referenceRays','matchedPairs','primitiveMixed','doubleSplit','physical'])totals[k]=out.rows.reduce((v,r)=>v+r[k],0);
const expected=JSON.parse(fs.readFileSync(new URL('./universal-nonpure-arms.json',import.meta.url)));
if(JSON.stringify({...out,totals})!==JSON.stringify(expected))throw Error('universal nonpure arm replay mismatch');
console.log(JSON.stringify(totals));
