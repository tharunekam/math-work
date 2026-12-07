import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {solveProjection} from './origin-domains.mjs';
import {replayProjectionCertificate} from './independent-domains.mjs';
const r=JSON.parse(readFileSync(new URL('radius60.json',import.meta.url),'utf8'));
for(const {axis,input,receipt,independent} of r.rows){
 assert.equal(input.margin,1);
 assert.equal(receipt.status,'excluded');
 assert.deepEqual(solveProjection(input,receipt.rounds.map(s=>s.limit)),receipt);
 assert.deepEqual(replayProjectionCertificate(input,receipt.rounds.map(s=>s.pending)),independent);
 console.log(axis,independent.ordinal,'excluded');
}
