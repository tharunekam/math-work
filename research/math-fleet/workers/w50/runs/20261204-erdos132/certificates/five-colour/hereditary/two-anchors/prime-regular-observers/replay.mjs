import {readFileSync} from 'node:fs';
import {cover} from './triple-signatures.mjs';
const rows=JSON.parse(readFileSync(new URL('./signature-receipts.json',import.meta.url),'utf8'));
for(const row of rows){const actual=cover(row.m,row.records.length);if(JSON.stringify(actual)!==JSON.stringify(row))throw Error('certificate mismatch at '+row.m);console.log(row.m,actual.records.map(k=>k.remaining).join(' → '));}
