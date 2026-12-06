import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {verifyRankTwelve} from './search.mjs';
const receipt=JSON.parse(readFileSync(new URL('./search.json',import.meta.url),'utf8'));
console.log(JSON.stringify(verifyRankTwelve(receipt,assert)));
