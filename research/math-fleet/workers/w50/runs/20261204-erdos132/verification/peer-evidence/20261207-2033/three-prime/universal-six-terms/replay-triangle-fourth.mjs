import fs from 'node:fs';
import {fourth} from './triangle-fourth-sieve.mjs';
const actual=fourth();if(JSON.stringify(actual)!==JSON.stringify(JSON.parse(fs.readFileSync(new URL('./triangle-fourth-rows.json',import.meta.url)))))throw Error('fourth step mismatch');
console.log(actual.out);
