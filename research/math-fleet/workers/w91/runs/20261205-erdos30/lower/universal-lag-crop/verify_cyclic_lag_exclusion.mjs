#!/usr/bin/env node
// Compare the exact integer crop, its cross-multiplied test and both parity boundaries.
import assert from 'node:assert/strict';
import { createHash } from 'node:crypto';
import { readFileSync } from 'node:fs';
import { dirname,join } from 'node:path';
import { fileURLToPath } from 'node:url';

const endpoint=(k,M,H)=>Math.floor(Math.max(0,2*H*M-k*(k-1))/(2*k))+1;
const good=(H,q,N)=>(2*H-1)*q<2*N||((2*H-1)*q===2*N&&q<2*H);
const sha=b=>createHash('sha256').update(b).digest('hex');
let generic=0,bose=0,tieSmaller=0,tieLarger=0,newFits=0;
for(let k=1;k<=55;k++)for(let M=1;M<=250;M++)for(let H=0;H<=k;H++){
  const L=endpoint(k,M,H);
  for(let N=Math.max(1,L-2);N<=L+2;N++){
    assert.equal(L<=N,2*H*M<2*k*N+k*(k-1));++generic;
  }
}
for(let H=1;H<=512;H++)for(let q=H+1;q<=3*H+2;q++){
  const L=endpoint(q,q*q-1,H);
  for(let N=Math.max(1,L-2);N<=L+2;N++){
    assert.equal(L<=N,good(H,q,N));++bose;
    if((2*H-1)*q===2*N){if(q<2*H)++tieSmaller;else++tieLarger;}
    if(L<=N&&Math.floor(N/H)<q)++newFits;
  }
}
assert.equal(endpoint(7,48,4),25);
assert.equal(good(4,7,25),true);assert.equal(Math.floor(25/4),6);
assert.equal(endpoint(101,10200,100),10050);
assert.equal(good(100,101,10050),true);assert.equal(Math.floor(10050/100),100);
const d=dirname(fileURLToPath(import.meta.url));
console.log(JSON.stringify({generic_budget_tests:generic,bose_tests:bose,
  favorable_exact_ties:tieSmaller,unfavorable_exact_ties:tieLarger,
  passing_bose_cases_beyond_earlier_N_div_H:newFits,
  arithmetic_examples:[{N:25,H:4,q:7},{N:10050,H:100,q:101}],
  source_sha256:sha(readFileSync(join(d,'CyclicLagExclusion.lean'))),
  verifier_sha256:sha(readFileSync(fileURLToPath(import.meta.url)))},null,2));
