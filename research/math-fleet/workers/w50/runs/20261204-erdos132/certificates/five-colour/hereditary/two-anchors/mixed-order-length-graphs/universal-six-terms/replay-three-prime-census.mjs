import fs from 'node:fs';
import {receipt} from './three-prime-census.mjs';
const r=receipt();if(JSON.stringify(r)!==JSON.stringify(JSON.parse(fs.readFileSync(new URL('./three-prime-census.json',import.meta.url)))))throw Error('three-prime census mismatch');
console.log(JSON.stringify(r));
