import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
import assert from 'node:assert/strict';
import {cap23} from '../mixed.mjs';
import {partitionUpper,policy23,refinements,verifyPolicy} from './policy.mjs';
/** Exact capacity upper bounds on masked contiguous blocks of width at most 20. */
export function capacities20(){
  const table=new Uint8Array(1<<20);
  for(let w=1;w<table.length;w++){
    let d=1,hits=0;
    for(;3*d<20;d++){hits=w&(w>>>d)&(w>>>(2*d))&(w>>>(3*d));if(hits)break;}
    if(!hits){table[w]=table[w&(w-1)]+1;continue;}
    const bit=hits&-hits;
    table[w]=Math.max(table[w^bit],table[w^(bit<<d)],table[w^(bit<<(2*d))],table[w^(bit<<(3*d))]);
  }
  return table;
}
const read=p=>readFileSync(new URL(p,import.meta.url)),expected=JSON.parse(read('receipt.json')),actual=Buffer.from(read('policy.b64').toString().trim(),'base64');
const c=cap23(),upper=partitionUpper(capacities20()),p=policy23(c,upper);
assert.deepEqual(Buffer.from(p.bytes),actual);assert.equal(createHash('sha256').update(actual).digest('hex'),expected.sha256);assert.deepEqual(p.stats,expected.policy);assert.deepEqual(refinements(c,upper),expected.rounds);assert.deepEqual(verifyPolicy(c,upper,actual),expected.verification);console.log(JSON.stringify(expected.verification));
