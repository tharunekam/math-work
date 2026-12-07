import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { findBoundaryMargin } from '../boundary-margin.mjs';
import { solveProjection } from '../projection.mjs';
import { replayProjectionCertificate } from '../independent.mjs';
import { countPartitions } from '../refinement-expansion/subset-partitions.mjs';

const record = JSON.parse(readFileSync(new URL('certificate.json',import.meta.url),'utf8'));
const hex = ks => ks.reduce((m,k)=>m|(1n<<BigInt(k-1)),0n).toString(16);
function checkProjection(input,primary,independent) {
  assert.equal(primary.status,'excluded');
  assert.deepEqual(solveProjection(input,primary.rounds.map(r=>r.limit)),primary);
  assert.deepEqual(replayProjectionCertificate(input,primary.rounds.map(r=>r.pending)),independent);
}
const excluded = new Set();
for (const [mask, {input,primary,ind}] of record.smallerComponents) {
  assert.equal(input.margin,1);
  assert.equal(hex(input.labels),mask);
  checkProjection(input,primary,ind);
  excluded.add(mask);
}
for (const {mask,N,fixed,input,primary,independent,counts} of record.cases) {
  assert.equal(hex(input.labels),mask);
  assert.equal(input.width,input.height);
  let all=BigInt('0x'+mask);
  for(const h of fixed){
    const m=BigInt('0x'+h);
    assert.equal(all&m,0n);
    all|=m;
  }
  assert.equal(all,(1n<<BigInt(N))-1n);
  assert.equal(findBoundaryMargin(input.labels,input.width).margin,input.margin);
  checkProjection(input,primary,independent);
  assert.deepEqual(countPartitions(input,excluded),counts);
  assert.equal(counts[3],0);
  console.log(N,input.width,mask,independent.ordinal,counts[0],'excluded');
}
