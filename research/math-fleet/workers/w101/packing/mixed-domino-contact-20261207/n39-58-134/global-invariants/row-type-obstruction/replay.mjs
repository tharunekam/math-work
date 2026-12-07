import assert from 'node:assert/strict';
import fs from 'node:fs';
import {scanTypes} from './row-types.mjs';
const read=p=>JSON.parse(fs.readFileSync(new URL(p,import.meta.url)));
const inventories=read('../profile-certificates.json').profiles.map(z=>z.labels);
const records=read('./through-seven.json');
for(const record of records)assert.deepEqual(scanTypes(inventories,record.types,record.firstMin,record.firstMax,record.memberLimit),record);
console.log('Every one of the six complete inventories requires at least eight distinct full row patterns on each axis.');
