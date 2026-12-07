import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import './check-seven-products-26.mjs';
import './check-PRIMO-L5103.mjs';
import './check-seven-conditioned-core.mjs';
import {verifiedInputs,recount,bound} from './check-seven-progression-bounds.mjs';
import {readCore} from './check-7-unbounded.mjs';
import {jointThresholds} from './seven-core.mjs';

const read = name => JSON.parse(readFileSync(new URL(name,import.meta.url),'utf8'));
const rows=read('seven-more-products-26.json');
for(const row of rows){
  const context=verifiedInputs.get(row.T);
  assert.equal(context.lastMultiplier,2**22);
  assert.equal(row.multiplier,2**26);
  assert.equal(context.lastQuota,row.previous_quota);
  assert.equal(recount(row,context.explicit,context.R,context.m,context.a,context.k),row.final_quota);
}
const high=read('seven-products-26.json').find(row=>row.T===10206);
const prime=BigInt(read('L5103-PRIMO3.json').n);
const original=verifiedInputs.get(10206);
assert.equal(original.R,prime);
const finalQuota=recount({...high,new_primes:[String(prime)]},original.explicit,original.R,
  original.m,original.a,original.k,p=>p===prime);
assert.equal(finalQuota,0);

const conditioned=read('seven-conditioned-core.json');
const M=BigInt(readCore[1].M),K=BigInt(readCore[1].K);
assert.equal(M%K,0n);
const unit=1n<<80n;
const gain=conditioned.map((record,s)=>{
  assert.equal(record.side,s);
  return (BigInt(record.guaranteed)-BigInt(jointThresholds[s]+1))*(M/K)**2n*unit;
});
const expected=read('seven-prime-conductors.json');
const proved=expected.map(row=>{
  const low=bound(row.maximum7,row.maximum3);
  return {...low,numerators:low.numerators.map((v,s)=>String(BigInt(v)+gain[s]))};
});
assert.deepEqual(proved,expected);
assert(proved.slice(0,4).every(row=>row.numerators.every(n=>BigInt(n)>0n)));
assert(proved.slice(4).every(row=>BigInt(row.numerators[1])>0n));
console.log('Certified mixed seven-adic and ternary conductor bounds',JSON.stringify(proved));
