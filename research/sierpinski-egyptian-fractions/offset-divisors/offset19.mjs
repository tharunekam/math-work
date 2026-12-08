import {readFileSync} from 'node:fs';
import {canonicalSurvivors} from './canonical-survivors.mjs';
export const allowedPrimeClasses = [1,2,7,8,10,11,12];
export function buildRows() {
  const rows={};
  for(const p of allowedPrimeClasses) {
    const allowed=[];
    for(let d=1;d<19;d++) {
      const e=Array.from({length:18},(_,i)=>i+1).find(v=>d*v%19===p);
      const bases=[1,d,e,d*e], entries=bases.flatMap(v=>[v,2*v,4*v]);
      if(!entries.some(a=>entries.some(b=>(a+b)%19===0 || (a+p*b)%19===0))) allowed.push(d);
    }
    rows[p]=allowed;
  }
  return rows;
}
export function classify(indices, limit=997) {
  const rows=buildRows(), totals={}, samples={};
  const primes=[];
  for(let q=2;q<=limit;q++) if(primes.every(p=>q%p!==0)) primes.push(q);
  for(const k of indices) {
    const p=278460n*BigInt(k)+1n;
    const n=13923*k+1;
    if (!Number.isSafeInteger(n) || 20n*BigInt(n)!==p+19n) throw Error('unsafe quotient');
    const r=Number(p%19n),allowed=rows[r];
    const t=totals[r]??={total:0,witness:0,firstPrimeOnly:0};
    t.total++;
    let rem=n, divisors=new Map([[1,1]]), witness=0, firstPrime=false;
    for(const q of primes) {
      if(rem%q) continue;
      if(!allowed.includes(q%19)) {witness=q;firstPrime=true;break;}
      while(rem%q===0 && !witness) {
        rem/=q;
        for(const [a,d] of [...divisors]) {
          const b=a*(q%19)%19, dm=d*q;
          if(!allowed.includes(b)) {witness=dm;break;}
          if(!divisors.has(b)) divisors.set(b,dm);
        }
      }
      if(witness) break;
    }
    if(!witness) continue;
    t.witness++; t.firstPrimeOnly+=Number(firstPrime);
    const D=BigInt(witness),E=BigInt(n)/D, x=4n*BigInt(n);
    if(D*E!==BigInt(n)) throw Error('invalid d');
    const vals=[1n,D,E,D*E].flatMap(a=>[a,2n*a,4n*a]);
    let pair;
    for(const a of vals) {for(const b of vals) {
      const u=(a+b)%19n===0n,w=(a+p*b)%19n===0n;
      if(u||w){pair={a:String(a),b:String(b),weighted:!u};break;}
    } if(pair) break;}
    if(!pair || x%BigInt(pair.a) || x%BigInt(pair.b) || 5n*x-p!==19n || 5n*x>3n*p) throw Error('invalid H2 witness');
    if(!samples[r]) samples[r]={p:String(p),k,n:String(n),d:String(witness),x:String(x),...pair};
  }
  return {rows,limit,primes:primes.length,amount:indices.length,totals,samples};
}
if (import.meta.url === 'file://' + process.argv[1]) {
  const parent = readFileSync(process.argv[2], 'utf8');
  const lo=BigInt(process.argv[3] ?? '1000000000000000'), hi=BigInt(process.argv[4] ?? '100000000000000000');
  const survivors=canonicalSurvivors(parent,hi,lo);
  const result=classify(survivors.indices); result.range=[String(lo),String(hi)]; result.census=survivors.metadata;
  console.log(JSON.stringify(result,null,2));
}
