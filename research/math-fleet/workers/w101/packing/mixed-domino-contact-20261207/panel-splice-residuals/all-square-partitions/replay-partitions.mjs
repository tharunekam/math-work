import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { solveProjection } from '../projection.mjs';
import { replayProjectionCertificate } from '../independent.mjs';
import { partitionAudit } from './partitions.mjs';

const read = path => JSON.parse(readFileSync(new URL(path, import.meta.url),'utf8'));
const cases = read('../results.json').cases;
const certificate = read('certificate.json');
const unavailable = new Set();
for (const [mask, {input,primary,ind}] of certificate.components) {
  assert.equal(input.margin,1);
  const actual = input.labels.reduce((a,k)=> a | (1n<<BigInt(k-1)),0n).toString(16);
  assert.equal(actual, mask);
  assert.equal(primary.status,'excluded');
  assert.deepEqual(solveProjection(input,primary.rounds.map(r=>r.limit)),primary);
  assert.deepEqual(replayProjectionCertificate(input,primary.rounds.map(r=>r.pending)),ind);
  unavailable.add(mask);
}
for (const row of cases) {
  const {mask,...previous}=certificate.partitions.find(r=>r.mask===row.mask);
  const now=partitionAudit(row.input,unavailable);
  assert.deepEqual(now,previous);
  assert.equal(now.unresolved,0);
  console.log(mask,now.partitions,now.oppositeSurvivors,'excluded');
}
