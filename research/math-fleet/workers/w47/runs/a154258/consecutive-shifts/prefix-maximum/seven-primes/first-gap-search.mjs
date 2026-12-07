// Exhaustive search for the first two ordinary 126-site blocks starting 20 apart.
// Run with Node.js. All integer arithmetic is exact below 2^53.
const offsets = [0,6,12,20,26,32,44,60,66,72,80,104,116];
const expected = 477824319377, limit=(expected-167)/210, cutoff=10000;
const primes=[];
for(let p=11;p<=cutoff;p++){
  let prime=true;
  for(let d=2;d*d<=p;d++)if(p%d===0){prime=false;break;}
  if(prime)primes.push(p);
}
const masks=primes.map(p=>Uint8Array.from({length:p},(_,r)=>
  offsets.every(d=>(167+210*r+d)%p!==0)?1:0));
let period=1,residues=[0];
for(let i=0;i<6;i++){
  const p=primes[i],next=[];
  for(let t=0;t<p;t++)for(const r of residues){
    const k=period*t+r;
    if(masks[i][k%p])next.push(k);
  }
  residues=next;period*=p;
}
const fast=primes.slice(6,17);
const pre=fast.map(p=>Uint8Array.from(residues,k=>k%p));
const counts={initial:0,first_wheel:0,through_17_primes:0,through_10000:0,trial_checked:0};
const initial=[],survivors=[];
function test(k,out){
  const b=167+210*k;
  counts.trial_checked++;
  for(const d of offsets){
    const n=b+d;
    for(let q=2;q*q<=n;q++)if(n%q===0){
      out.push({k,b,offset:d,divisor:q});
      return false;
    }
  }
  return true;
}
function replay(){
  let start=0;
  for(;167+210*start<=cutoff;start++){
    counts.initial++;
    if(test(start,initial))return start;
  }
  for(let block=0;block*period<=limit;block++){
    const origin=block*period;
    const lookups=fast.map((p,i)=>Uint8Array.from({length:p},(_,r)=>masks[6+i][(r+origin%p)%p]));
    check:for(let j=0;j<residues.length;j++){
      const k=origin+residues[j];
      if(k<start||k>limit)continue;
      counts.first_wheel++;
      for(let i=0;i<fast.length;i++)if(!lookups[i][pre[i][j]])continue check;
      counts.through_17_primes++;
      for(let i=17;i<primes.length;i++)if(!masks[i][k%primes[i]])continue check;
      counts.through_10000++;
      if(test(k,survivors))return k;
    }
  }
  throw Error("No pair found");
}
const k=replay(),base=167+210*k;
if(base!==expected)throw Error("Unexpected first pair");
const result={base,next_base:base+20,k,period,residues_per_period:residues.length,counts,initial,survivors};
console.log(JSON.stringify(result));
