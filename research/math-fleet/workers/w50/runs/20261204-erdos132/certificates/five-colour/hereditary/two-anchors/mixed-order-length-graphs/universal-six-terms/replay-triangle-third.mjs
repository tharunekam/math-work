import fs from 'node:fs';
import {third} from './triangle-third-sieve.mjs';
const out=Object.fromEntries(['np','mirrorPure','mirrorRelative'].map(k=>[k,third(k,0,200)]));
if(JSON.stringify(out)!==JSON.stringify(JSON.parse(fs.readFileSync(new URL('./triangle-third-rows.json',import.meta.url)))))throw Error('third step mismatch');
console.log(Object.values(out).flatMap(v=>v.physical));
