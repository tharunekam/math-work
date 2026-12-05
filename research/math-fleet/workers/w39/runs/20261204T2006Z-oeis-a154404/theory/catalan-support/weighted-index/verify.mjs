import { readFileSync } from 'node:fs';
import { fileURLToPath } from 'node:url';
import { execFileSync } from 'node:child_process';
import assert from 'node:assert/strict';

const old = JSON.parse(execFileSync(process.execPath, [fileURLToPath(new URL('../count-wheel-primes.mjs', import.meta.url))], {encoding:'utf8'}));
const data = old.exceptionalOddPrimes.map(({p,period:P})=>{
  const seq=[]; let a=0n,b=1n,mod=BigInt(p);
  for(let i=0;i<P;i++){seq.push(String(a));[a,b]=[b,(a+b)%mod]}
  if(a!==0n||b!==1n)throw Error('period mismatch');
  return {seq,P,p};
});

function evaluateWeighted(data,z,dmax=1440){
 const B=z.B,par=z.par,gcd=(x,y)=>y?gcd(y,x%y):x,w=z.w.map(BigInt);
 if(w.length!==B || B%6!==0 || w.some((v,i)=>v<0n || (Number(i%3!==0)!==par && v!==0n)))throw Error("Invalid weights");
 const W=w.reduce((a,b)=>a+b,0n),frac=(a,b)=>{const x=gcd(a,b);return [a/x,b/x]},greater=(a,b)=>a[0]*b[1]>b[0]*a[1],add=(a,b)=>frac(a[0]*b[1]+a[1]*b[0],a[1]*b[1]),mp=q=>q.reduce((a,b)=>a>b?a:b,0n);
 const rows=data.map(({seq,P,p})=>{let L=B*P/gcd(B,P),m=new Map();for(let j=0;j<L;j++)m.set(seq[j%P],(m.get(seq[j%P])||0n)+w[j%B]);return {p,P,f:frac(mp([...m.values()]),BigInt(L/B)*W)}});
 const gs={};function masses(g){if(gs[g])return gs[g];let a=new Array(g).fill(0n);for(let j=0;j<B;j++)a[j%g]+=w[j];return gs[g]=a}
 let tail=frac(2n*BigInt(B)*(mp(w.filter((x,i)=>i%2===0))+mp(w.filter((x,i)=>i%2===1))),BigInt(dmax+1)*W),peak="larger";
 for(let P=122;P<=dmax;P+=2){const g=gcd(P,B),m=masses(g);let max=[0n,0n];for(let i=0;i<P;i++){let partner= i%2===1 ?(P-i)%P : P%4===0?(P+P/2-i)%P:i;let v=m[i%g];if(partner!==i)v+=m[partner%g];if(v>max[i%2])max[i%2]=v}let t=frac(BigInt(g)*(max[0]+max[1]),BigInt(P)*W);if(greater(t,tail)){tail=t;peak=P}}
 const values=rows.concat(Array(35).fill({p:"tail",P:peak,f:tail})).sort((a,b)=>greater(a.f,b.f)?-1:greater(b.f,a.f)?1:0);const totals=[];let sum=[0n,1n];for(let k=0;k<35;k++){sum=add(sum,values[k].f);totals.push(sum.map(String))}let k=0;while(k<totals.length&&BigInt(totals[k][0])<3n*BigInt(totals[k][1]))k++;
 return {target_parity:par?"even":"odd",index_modulus:B,weight_sum:String(W),weights:w.map(String),max_unlisted_period_checked:dmax,tail_bound:tail.map(String),worst_period:peak,max_excluded_prime_count:k,minimum_odd_prime_count:k+1,sum_at_excluded_count:totals[k-1],ranked:values.slice(0,k).map(x=>({p:x.p,period:x.P,frequency:x.f.map(String)}))};
}

const inputs=JSON.parse(readFileSync(new URL('./weights.json',import.meta.url)));
const expected=JSON.parse(readFileSync(new URL('./receipt.json',import.meta.url)));
const result=inputs.map(z=>evaluateWeighted(data,z));
assert.deepEqual(result,expected);
console.log(JSON.stringify(result.map(x=>[x.target_parity,x.minimum_odd_prime_count,x.sum_at_excluded_count])));
