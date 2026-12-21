import {readFileSync} from 'node:fs';
import {buildRows} from './offset19.mjs';

// For each row r, count reduced residues modulo independent primes q>127.
// A q outside its divisor row cannot divide (p+19)/20 in a failing candidate.
// The current mask period has no prime divisor larger than 127.
export function independentSieve(rows, bounds=[1000,10000,100000,1000000]) {
  const limit=Math.max(...bounds), composite=new Uint8Array(limit+1);
  for(let a=2;a*a<=limit;a++) if(!composite[a]) for(let b=a*a;b<=limit;b+=a)composite[b]=1;
  const scale=10n**20n, records={};
  for(const [r,row] of Object.entries(rows)) {
    let lo=scale,hi=scale,integerLo=scale,integerHi=scale,num=0;
    const obs={};
    for(let q=128;q<=limit;q++) {
      if(!composite[q]&&!row.includes(q%19)) {
        num++;
        const t=BigInt(q);
        lo=lo*(t-2n)/(t-1n);
        hi=(hi*(t-2n)+t-2n)/(t-1n);
        integerLo=integerLo*(t-1n)/t;
        integerHi=(integerHi*(t-1n)+t-1n)/t;
      }
      if(bounds.includes(q)) obs[q]={excluded_primes:num,prime_fraction_scaled:[String(lo),String(hi)],integer_fraction_scaled:[String(integerLo),String(integerHi)]};
    }
    records[r]=obs;
  }
  const averages={};
  for(const b of bounds) {
    const rr=Object.values(records).map(v=>v[b]);
    const ceilMean=(label)=>String((rr.reduce((s,v)=>s+BigInt(v[label][1]),0n)+BigInt(rr.length-1))/BigInt(rr.length));
    averages[b]={prime_upper_scaled:ceilMean('prime_fraction_scaled'),integer_upper_scaled:ceilMean('integer_fraction_scaled')};
  }
  return {scale:String(scale),cutoffs:bounds,first_eligible_prime:131,records,averages};
}

export function includeMaskPrimes(parent,first,rows) {
  const block=parent.slice(parent.lastIndexOf('def H2 : Prop :=')).match(/\(\[\(11,1594\)(.*?)\] : List \(ℕ × ℕ\)\)/s);
  if(!block) throw Error('canonical mask list missing');
  const masks=Array.from(block[0].matchAll(/\((\d+),(\d+)\)/g),x=>[Number(x[1]),BigInt(x[2])]);
  if(masks.length!==25 || masks.some(([q,v])=>v & 1n)) throw Error('unexpected residue list, zero residues require different prime weights');
  const out={};
  for(const [r,row] of Object.entries(rows)){
    let a=1n,b=1n;const factors=[];
    for(const q of [2,5]) if(!row.includes(q%19)) {a*=BigInt(q-1);b*=BigInt(q);factors.push([q,q-1,q]);}
    for(const [q,mask] of masks){
      if(q===19 || row.includes(q%19)) continue;
      if((mask>>BigInt((q-19%q)%q))&1n){
        const h=mask.toString(2).replaceAll('0','').length;
        a*=BigInt(h-1);b*=BigInt(h);factors.push([q,h-1,h]);
      }
    }
    out[r]={numerator:String(a),denominator:String(b),factors,cutoffs:{}};
    for(const limit of first.cutoffs){
      const base=first.records[r][limit],old={};
      for(const key of ['prime_fraction_scaled','integer_fraction_scaled']) {
        const [lo,hi]=base[key].map(BigInt);
        old[key]=[String(lo*a/b),String((hi*a+b-1n)/b)];
      }
      out[r].cutoffs[limit]=old;
    }
  }
  const means={};
  for(const limit of first.cutoffs){
    means[limit]={};
    for(const key of ['prime_fraction_scaled','integer_fraction_scaled']){
      const R=Object.values(out);
      means[limit][key]=String((R.reduce((s,v)=>s+BigInt(v.cutoffs[limit][key][1]),0n)+BigInt(R.length-1))/BigInt(R.length));
    }
  }
  return {scale:first.scale,independent_sieve:first,small_prime_class_factors:out,combined_mean_upper:means};
}
if(import.meta.url==='file://'+process.argv[1]) {
  const rows=buildRows(),r=independentSieve(rows);
  console.log(JSON.stringify(includeMaskPrimes(readFileSync(process.argv[2],'utf8'),r,rows),null,2));
}
