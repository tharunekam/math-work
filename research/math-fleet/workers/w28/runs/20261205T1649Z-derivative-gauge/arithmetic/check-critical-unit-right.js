'use strict';

// Independent integer-inverse, unit-right-bin check. It enumerates shifted primes
// u=p-2 and reconstructs the raw defect K via phi(K)/K=(u+1)/(2phi(u)).
function fac(n, small) {
  const powers=[];
  for (const q of small) {
    if (q*q>n) break;
    if (n%q!==0) continue;
    let e=0;
    do {n/=q; ++e;} while(n%q===0);
    powers.push([q,e]);
  }
  if(n>1) powers.push([n,1]);
  return powers;
}
function gcd(a,b) { while(b) [a,b]=[b,a%b]; return a; }

function recoverOddLabel(a,b,small) {
  const g=gcd(a,b);
  a/=g; b/=g;
  let label=1n, last=Infinity;
  while(a!==b) {
    if(a>b||b%2===0) return null;
    const fb=fac(b,small);
    if(fb.some(([,e])=>e!==1)) return null;
    const q=fb[fb.length-1][0];
    if(q>=last) return null;
    const h=gcd(a,q-1);
    a/=h; b=b/q*((q-1)/h);
    label*=BigInt(q); last=q;
  }
  return label;
}

function scanUnitRight(Q) {
  const hi=Math.floor(5*Q/4);
  if (!Number.isSafeInteger(Q) || Q<64 || hi>150000000) throw Error('out of check range');
  // This independent sieve covers all odd integers up to hi, without segments.
  const compositeOdd=new Uint8Array(1+(hi>>1));
  for(let n=3;n*n<=hi;n+=2) if(!compositeOdd[n>>1])
    for(let t=n*n;t<=hi;t+=2*n) compositeOdd[t>>1]=1;
  const small=[2];
  for(let n=3;n*n<=2*hi;n+=2) if(!compositeOdd[n>>1]) small.push(n);
  const hits=[];
  let testedPrimes=0;
  const first=Q+(1-Q%8+8)%8;
  for(let p=first;p<=hi;p+=8) {
    if(compositeOdd[p>>1]) continue;
    ++testedPrimes;
    const u=p-2, fs=fac(u,small);
    if(fs.some(([,e])=>e>1)) continue;
    const tot=fs.reduce((v,[q])=>v*(q-1),1);
    if(gcd(u,tot)!==1 || 2*tot<u+1) continue;
    const K=recoverOddLabel(u+1,2*tot,small);
    if(K===null) continue;
    if(fs.some(([q])=>K%BigInt(q)===0n)) continue;
    const n=K*BigInt(u);
    if(n%3n!==0n || n%9n===0n) continue;
    // K's support primes divide 2phi(u) at each inverse step and strictly
    // decrease. Its largest is the largest reduced initial denominator prime.
    const den=(2*tot)/gcd(u+1,2*tot);
    const fk=fac(den,small);
    const largestK=fk.length ? fk[fk.length-1][0] : 1;
    if(Math.max(largestK, fs[fs.length-1][0])>=Q) continue;
    const k=u%3===0?1:3;
    hits.push({p,k,m:String(n/3n),K:String(K)});
  }
  return {Q,testedPrimes,hits};
}
if(require.main===module) console.log(JSON.stringify([16777216,80000000].map(scanUnitRight),null,2));
module.exports={scanUnitRight};
