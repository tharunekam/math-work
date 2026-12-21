import {readFileSync} from 'node:fs';
export function incomparableSieve(parent,mMax,qMax,onlyR=0) {
  const target=parent.slice(parent.lastIndexOf('def H2 : Prop :='));
  const raw=target.match(/\(\[\(11,1594\)(.*?)\] : List \(ℕ × ℕ\)\)/s)[0];
  const masks=new Map(Array.from(raw.matchAll(/\((\d+),(\d+)\)/g),x=>[Number(x[1]),BigInt(x[2])]));
  if(masks.size!==25||qMax<127||qMax<mMax)throw Error('unexpected bounds');
  const sieve=new Uint8Array(qMax+1),primes=[];
  for(let q=2;q<=qMax;q++)if(!sieve[q]){primes.push(q);if(q*q<=qMax)for(let v=q*q;v<=qMax;v+=q)sieve[v]=1;}
  const gcd=(a,b)=>b?gcd(b,a%b):a, bad=new Map();
  let offsets=0,active=0,triples=0;
  for(const m of primes){
    if(m>mMax)break;
    if(m%5!==4)continue;
    const u=gcd(55692,(m+1)/5),ds=[];
    for(let r=2;r<=u;r++)if(u%r===0&&(!onlyR||r===onlyR))ds.push(r);
    if(!ds.length)continue;offsets++;
    let used=false;
    for(const r of ds)for(let q=m-r;q<=qMax;q+=m){
      if(q<=r||q===5||sieve[q])continue;
      if(m%q===0)throw Error('invalid forbidden zero class');
      const c=(q-m%q)%q,record=bad.get(q)??new Set();record.add(c);bad.set(q,record);used=true;triples++;
    }
    if(used)active++;
  }
  const scale=10n**30n,up=(a,b)=>(a+b-1n)/b;
  let pu=scale,iu=scale,pl=scale,il=scale, effective=0,removed=0;
  let firstEffective=null;
  for(const q of primes){
    const exc=bad.get(q);if(!exc)continue;
    let hP=q-1,hI=q,b=exc.size;
    if(278460%q===0){hP=hI=1;b=Number(exc.has(1));}
    else if(masks.has(q)){
      const mask=masks.get(q);
      if(mask&1n)throw Error('unexpected nonunit possible value for prime density');
      hP=hI=mask.toString(2).replaceAll('0','').length;
      b=[...exc].filter(v=>Boolean(mask>>BigInt(v)&1n)).length;
    }
    if(!b)continue;
    if(b>hP||b>hI)throw Error('invalid number of excluded classes');
    effective++;removed+=b;firstEffective??=q;
    pu=up(pu*BigInt(hP-b),BigInt(hP));pl=pl*BigInt(hP-b)/BigInt(hP);
    iu=up(iu*BigInt(hI-b),BigInt(hI));il=il*BigInt(hI-b)/BigInt(hI);
  }
  return {offset_prime_bound:mMax,trial_prime_bound:qMax,prescribed_r:onlyR||'any divisor r>1 of forced u',eligible_offsets:offsets,active_offsets:active,geometric_triples:triples,effective_trial_primes:effective,distinct_effective_excluded_classes:removed,first_effective_prime:firstEffective,rounding_scale:String(scale),prime_remaining_fraction:[String(pl),String(pu)],integer_remaining_fraction:[String(il),String(iu)]};
}
if(import.meta.url==='file://'+process.argv[1]){
 const canonical=readFileSync(process.argv[2],'utf8'),results=[];
 for(const m of [839,10000,100000])for(const r of [0,2])results.push(incomparableSieve(canonical,m,1000000,r));
 console.log(JSON.stringify(results,null,2));
}
