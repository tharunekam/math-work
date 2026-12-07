import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';

const certificates=JSON.parse(readFileSync(new URL('seven-new-order-certificates.json',import.meta.url),'utf8'));
function fibPair(index,modulus){
  let a=0n,b=1n;
  for(const bit of index.toString(2)){
    const c=(a*(2n*b-a+modulus))%modulus;
    const d=(a*a+b*b)%modulus;
    if(bit==='0'){a=c;b=d;}else{a=d;b=(c+d)%modulus;}
  }
  return [a.toString(),b.toString()];
}
for(const record of certificates){
  const p=BigInt(record.prime),t=record.exact_true_period,cut=BigInt(record.trial_divisors_through);
  assert(cut*cut<=p && (cut+1n)**2n>p);
  for(let divisor=2n;divisor<=cut;divisor++)assert(p%divisor!==0n);
  assert.deepEqual(fibPair(t,p),['0','1']);
  assert.deepEqual(record.fibPair,['0','1']);
  const factors=[2,3,7].filter(q=>t%q===0);
  let remainder=t;
  for(const q of factors)while(remainder%q===0)remainder/=q;
  assert.equal(remainder,1);
  const quotients=factors.map(q=>{
    const pair=fibPair(t/q,p);
    assert.notDeepEqual(pair,['0','1']);
    return [t/q,...pair];
  });
  assert.deepEqual(quotients,record.proper_quotients);
}
console.log('Determined all five exact periods by trial division and modular Fibonacci doubling.');
