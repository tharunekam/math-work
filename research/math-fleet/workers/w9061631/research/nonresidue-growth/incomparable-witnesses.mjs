import {readFileSync} from 'node:fs';
import {canonicalSurvivors} from './canonical-survivors.mjs';
export function prescribedWitnesses(indices, offsets, bound=997) {
  const gcd=(a,b)=>b?gcd(b,a%b):a;
  const pairs=[],byQ=new Map();
  for(let q=2;q<=bound;q++){
    if(Array.from({length:Math.floor(Math.sqrt(q))-1},(_,i)=>i+2).some(t=>q%t===0))continue;
    for(const m of offsets){
      const u=gcd(55692,(m+1)/5);
      for(let r=2;r<=u;r++)if(u%r===0 && q>r && (q+r)%m===0 && q!==5){
        const pair={m,r,q};
        pairs.push(pair);const v=byQ.get(q)??new Map();
        const want=(q-(m%q))%q;const prior=v.get(want)??[];prior.push(pair);v.set(want,prior);byQ.set(q,v);
      }
    }
  }
  const all=[...byQ];let hit=0,hitTwo=0,several=0;
  const distribution={},examples=[];
  for(const k of indices) {
    const p=278460n*BigInt(k)+1n, distinct=new Set();let hasTwo=false,first=null;
    for(const [q,t] of all){
      const residue=((278460%q)*(k%q)+1)%q;
      const candidates=t.get(residue);if(!candidates)continue;
      for(const row of candidates){
        const M=BigInt(row.m),R=BigInt(row.r),Q=BigInt(q),x=(p+M)/5n;
        if(5n*x-p!==M||5n*x>3n*p||x%R||x%Q||(Q+R)%M||R<=1n||R>=Q||Q%R===0n||R%Q===0n)throw Error('invalid incomparable witness');
        distinct.add(row.m);hasTwo||=row.r===2;first??={p:String(p),x:String(x),...row};
      }
    }
    distribution[distinct.size]=(distribution[distinct.size]??0)+1;
    if(distinct.size){hit++;if(examples.length<8)examples.push(first);}
    if(hasTwo)hitTwo++;if(distinct.size>=2)several++;
  }
  return {total:indices.length,distinct_positive_candidates:hit,with_fixed_two:hitTwo,with_at_least_two_distinct_first_denominators:several,distribution,examples,prime_cutoff:bound,number_of_unbounded_sufficient_congruences:pairs.length,prime_offsets:offsets};
}
function prime64(n) {
  if(n<2n)return false;
  for(const q of [2n,3n,5n,7n,11n,13n,17n,19n,23n,29n,31n,37n])if(n%q===0n)return n===q;
  let d=n-1n,s=0;while(!(d&1n)){s++;d>>=1n;}
  for(const a0 of [2n,325n,9375n,28178n,450775n,9780504n,1795265022n]){
    let a=a0%n;if(!a)continue;
    let z=1n,k=d;while(k){if(k&1n)z=z*a%n;a=a*a%n;k>>=1n;}
    if(z===1n||z===n-1n)continue;
    let ok=false;for(let j=1;j<s;j++){z=z*z%n;if(z===n-1n){ok=true;break;}}
    if(!ok)return false;
  }return true;
}
function factor(x) {
  if(!Number.isSafeInteger(x))throw Error('precision');
  const factors=[];
  for(let q=2;q*q<=x;q+=(q===2?1:2)){
    if(x%q)continue;let e=0;while(x%q===0){x/=q;e++;}factors.push([q,e]);
  }
  if(x>1)factors.push([x,1]);return factors;
}
export function findExamples(ks,offsets) {
  const gcd=(a,b)=>b?gcd(b,a%b):a, pcs=[];
  for(const m of offsets){
    const u=gcd(55692,(m+1)/5);
    for(let r=2;r<=u;r++)if(u%r===0)for(let q=m-r;q<=997;q+=m)
      if(q>r&&q!==5&&prime64(BigInt(q)))pcs.push([m,r,q]);
  }
  const ans=[];
  for(const k of ks){
    const p=278460n*BigInt(k)+1n;if(!prime64(p))continue;
    for(const [m,r,q] of pcs){const M=BigInt(m),X=(p+M)/5n;if(X%BigInt(q))continue;
      const x=Number(X);if(!Number.isSafeInteger(x))break;
      const fs=factor(x),res=new Set([1]);for(const [a,e] of fs)for(let j=0;j<e;j++)for(const y of [...res])res.add(y*(a%m)%m);
      const pm=Number(p%M);
      if([...res].some(d=>(d+1)%m===0 || (d+pm)%m===0 || (1+d*pm)%m===0))continue;
      if(res.has(0)||fs.reduce((n,[a,e])=>n*BigInt(a)**BigInt(e),1n)!==X||X%BigInt(r)||(r+q)%m||r<=1||r>=q)throw Error('bad witness');
      ans.push({p:String(p),m,r,q,x:String(X),factorization:fs,divisor_residues:[...res].sort((a,b)=>a-b),p_mod_m:pm});
      if(ans.length===3)return ans;
    }
  }return ans;
}
const offsets=[19,29,59,79,89,109,139,149,179,199,229,239,269,349,359,379,389,409,419,439,449,479,499,509,569,599,619,659,709,719,739,769,809,829,839];
export function trialPrime(p) {
 const n=Number(p);if(!Number.isSafeInteger(n) || BigInt(n)!==BigInt(p))throw Error('outside exact integer bounds');
 if(n<2)return false;if(n%2===0)return n===2;
 for(let q=3;q*q<=n;q+=2)if(n%q===0)return false;return true;
}
if(import.meta.url==='file://'+process.argv[1]) {
 const parent=readFileSync(process.argv[2],'utf8'),c=canonicalSurvivors(parent,10n**17n,10n**15n);
 const census=prescribedWitnesses(c.indices,offsets);
 const e=findExamples(c.indices.filter(k=>278460n*BigInt(k)+1n<=3n*10n**15n),offsets);
 for(const item of e)if(!trialPrime(item.p)||!item.factorization.every(([q])=>trialPrime(q)))throw Error('trial primality check failed');
 console.log(JSON.stringify({census,prime_examples:e,primality_check:'Trial division through the square root on each reported denominator and factor'},null,2));
}
