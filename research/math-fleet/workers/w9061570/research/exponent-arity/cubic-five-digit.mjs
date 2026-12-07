function cubicFiveDigitSuffix(lo,hi){
  if(!Number.isSafeInteger(lo)||!Number.isSafeInteger(hi)||lo<10000||hi>40000||lo>hi)throw Error("inclusive five-digit terminal range required");
  const composite=new Uint8Array(hi+1),primes=[],indices=[],width=[],decimal=[1,10,100,1000,10000,100000];
  for(let n=2;n<=hi;n++)if(!composite[n]){primes.push(n);indices[n]=primes.length-1;width[n]=String(n).length;for(let j=n*n;j<=hi;j+=n)composite[j]=1;}
  const isPrime=n=>Number.isSafeInteger(n)&&n>=2&&n<=hi&&!composite[n];
  const reduced=(x,m)=>(x%m+m)%m;
  function inv(x,m){let a=x,b=m,u=1n,v=0n;while(b){const t=a/b;[a,b]=[b,a%b];[u,v]=[v,u-t*v];}if(a!==1n)throw Error("noninvertible terminal decimal width");return reduced(u,m);}
  function prefixPairs(z,right,accept){
    for(let digits=1;digits<=width[right];digits++){
      const w=decimal[digits],p2=z%w,block=Math.floor(z/w);
      if(p2<decimal[digits-1]||p2>=right||p2===5||!isPrime(p2))continue;
      const a=block%10,p1=Math.floor(block/10);
      if(p1>=p2||p1===2||p1===5||!isPrime(p1))continue;
      if(a!==1&&!(p1===3&&(a===2||a===3))&&!(p1===7&&a===2))continue;
      accept(p1,a,p2);
    }
  }
  const counts={lo,hi,terminalPrimes:0,weightedSuffixPairs:0,shortPrefixResidues:0,decodedFactorizations:0,fixed:[]};
  for(const q of primes){
    if(q<lo)continue;
    const qb=BigInt(q),M=qb**3n,B=1000000n,end=10n*qb+3n;
    if(3n*M>=32000000n*B)continue;
    counts.terminalPrimes++;
    const modulus=Number(M),qIndex=indices[q],tables=new Map();
    for(let k=0;k<qIndex;k++){
      const p3=primes[k];if(p3<11)continue;
      const d3=width[p3],A3=BigInt(decimal[d3]*10),b3=BigInt(10*p3+1);
      const upperPrefix=(10*p3+2)*decimal[d3]+p3;
      if(!Number.isSafeInteger(upperPrefix)||BigInt(upperPrefix)>=M)throw Error("multiple prefix representatives");
      for(let d4=d3;d4<=5;d4++){
        const A4=BigInt(10*decimal[d4]),key=10*d3+d4;
        if(!tables.has(key)){
          const U=10n*A3*A4*B, I=inv(U%M,M);
          tables.set(key,{I,mul:reduced(-10n*B*I,M)});
        }
        const {I,mul}=tables.get(key);
        const cap=Number((320000n*BigInt(decimal[d3])*BigInt(decimal[d4])*B-1n)/(3n*M*BigInt(p3)));
        const minP=Math.max(p3+1,decimal[d4-1]),maxP=Math.min(q-1,decimal[d4]-1,cap);
        if(minP>maxP)continue;
        let left=k+1,right=qIndex;
        while(left<right){const mid=(left+right)>>>1;if(primes[mid]<minP)left=mid+1;else right=mid;}
        if(left>=qIndex||primes[left]>maxP)continue;
        const constant=(A3*A4+b3*A4+1n)*B+end;
        let prev=primes[left],z=Number(reduced((mul*BigInt(prev)-constant*I),M));
        for(let j=left;j<qIndex;j++){
          const p4=primes[j];if(p4>maxP)break;
          const delta=Number(mul)*(p4-prev);
          if(!Number.isSafeInteger(delta+z))throw Error("inexact residue update");
          z=(z+delta)%modulus;prev=p4;counts.weightedSuffixPairs++;
          if(z>upperPrefix||z<100)continue;
          counts.shortPrefixResidues++;
          prefixPairs(z,p3,(p1,a,p2)=>{
            counts.decodedFactorizations++;
            const P=BigInt(p1)**BigInt(a)*BigInt(p2)*BigInt(p3)*BigInt(p4);
            const n=P*M,code=((BigInt(10*z+1)*A3+b3)*A4+BigInt(10*p4+1))*B+end;
            if(code%M)throw Error("reconstructed word fails q-cubed divisibility");
            if(n===code)counts.fixed.push(String(n));
          });
        }
      }
    }
  }
  return counts;
}

function cubicFiveDigitProduct(lo,hi){
  if(!Number.isSafeInteger(lo)||!Number.isSafeInteger(hi)||lo<10000||hi>40000||lo>hi)throw Error("bad terminal interval");
  const M=1000000000,prime=[],seen=new Uint8Array(hi+1),d10=new Uint32Array(hi+1),inverses=new Uint32Array(hi+1),pow10=[1,10,100,1000,10000,100000];
  function inv(n){let a=BigInt(n),b=1000000000n,s=1n,t=0n;while(b>0n){const h=a/b;[a,b]=[b,a%b];[s,t]=[t,s-h*t];}if(a!==1n)throw Error('nonunit multiplier');return Number((s%1000000000n+1000000000n)%1000000000n);}
  function mul(a,b){const aw=a%10000,bw=b%10000,ah=(a-aw)/10000,bh=(b-bw)/10000;return (aw*bw+((ah*bw+bh*aw)%100000)*10000+(ah*bh%10)*100000000)%M;}
  for(let p=3;p<=hi;p+=2){if(p===5)continue;let ok=true;for(let d=3;d*d<=p;d+=2)if(p%d===0){ok=false;break;}if(ok){seen[p]=1;inverses[p]=inv(p);d10[p]=10**String(p).length;prime.push(p);if(mul(p,inverses[p])!==1)throw Error("failed inverse");}}
  const out={lo,hi,terminalPrimes:0,weightedSuffixPairs:0,smallCofactors:0,fullSuffixMatches:0,completePrefixDecodes:0,fixed:[]};
  for(let qi=0;qi<prime.length;qi++){
    const q=prime[qi];if(q<lo)continue;const Q=BigInt(q)**3n,B=1000000n,end=BigInt(q)*10n+3n;
    if(3n*Q>=32000000000000n)continue;
    const Qi=mul(inverses[q],mul(inverses[q],inverses[q]));out.terminalPrimes++;
    for(let j=3;j<qi;j++){
      const p4=prime[j],D4=d10[p4],A4=BigInt(10*D4);
      const suffix4=BigInt(10*p4+1)*B+end;
      const multiplier=mul(mul(Number(suffix4%BigInt(M)),Qi),inverses[p4]);
      const R4=BigInt(p4)*Q;
      for(let digits=2;digits<=String(p4).length;digits++){
        const D3=pow10[digits],floor=pow10[digits-1];
        const upper=Number((320000000000n*BigInt(D3)*BigInt(D4)-1n)/(3n*Q*BigInt(p4)));
        const last=Math.min(p4-1,D3-1,upper);
        if(last<floor)continue;
        let l=2,h=j;while(l<h){const mid=Math.floor((l+h)/2);if(prime[mid]<floor)l=mid+1;else h=mid;}
        const modSuffix=BigInt(10*D3)*A4*B;
        for(let i=l;i<j&&prime[i]<=last;i++){
          const p3=prime[i],T=mul(multiplier,inverses[p3]);out.weightedSuffixPairs++;
          if(!T||T>=Math.max(49,p3)*p3)continue;
          out.smallCofactors++;
          const suffix=(BigInt(10*p3+1)*A4+BigInt(10*p4+1))*B+end;
          const n=BigInt(T)*BigInt(p3)*R4;
          if(n%modSuffix!==suffix)continue;
          out.fullSuffixMatches++;
          const prefix=(n-suffix)/modSuffix;if(prefix<1n)continue;
          const word=String(prefix);if(!word.endsWith("1"))continue;
          const z=word.slice(0,-1);
          for(let cut=2;cut<z.length;cut++){
            if(z[cut]==="0")continue;
            const p2=Number(z.slice(cut)),e=Number(z[cut-1]),p1=Number(z.slice(0,cut-1));
            if(!(p1<p2&&p2<p3&&seen[p1]&&seen[p2]))continue;
            if(e!==1&&!(p1===3&&(e===2||e===3))&&!(p1===7&&e===2))continue;
            out.completePrefixDecodes++;
            if(p1**e*p2===T)out.fixed.push(String(n));
          }
        }
      }
    }
  }
  return out;
}

function testFiveDigitLifts(){
 const mod=(x,m)=>(x%m+m)%m;
 function inverse(x,m){let r=m,s=x,first=0n,second=1n;while(s){const u=r/s;[r,s]=[s,r-u*s];[first,second]=[second,first-u*second];}if(r!==1n)throw Error("bad control modulus");return mod(first,m);}
 let cases=0;
 for(const q of [10007,10009,11003,15013,19001,21767])for(const [p1,e] of [[3,1],[3,2],[3,3],[7,2],[11,1]])for(const p2 of [13,17,23])for(const p3 of [31,101,1009])for(const p4 of [2003,4001,9001]){
   const b=x=>BigInt(x),Q=b(q)**3n,A3=10n**b(String(p3).length+1),A4=10n**b(String(p4).length+1),B=1000000n;
   const X=b(String(p1)+String(e)+String(p2)+"1"),Z=(X-1n)/10n,P=b(p1)**b(e)*b(p2),n=P*b(p3)*b(p4)*Q;
   const stem=(X*A3+b(10*p3+1))*A4+b(10*p4+1),adjusted=n-stem*B;
   const I=inverse(10n*A3*A4*B,Q),recovered=mod(-((A3*A4+b(10*p3+1)*A4+b(10*p4+1))*B+adjusted)*I,Q);
   const M=1000000000n,tail=mod(b(10*p4+1)*B+adjusted,M),co=mod(tail*inverse(mod(b(p3)*b(p4)*Q,M),M),M);
   if(recovered!==Z||co!==P)throw Error("a positive planted lift was lost");
   if(mod(co*b(p3)*b(p4)*Q-tail+1n,M)===0n)throw Error("corrupted suffix accepted");
   cases++;
 }
 return {plantedCongruencePairs:cases,oneUnitMutationsRejected:cases};
}

import { readFileSync } from "node:fs";
import assert from "node:assert/strict";
const saved=JSON.parse(readFileSync(new URL("./cubic-five-digit.json",import.meta.url),"utf8"));
assert.deepEqual(testFiveDigitLifts(),saved.controls);
let next=saved.lo;
const sums=Object.fromEntries(Object.keys(saved.totals).map(k=>[k,0]));
for(const row of saved.rows){
  assert.equal(row.lo,next);
  const x=cubicFiveDigitSuffix(row.lo,row.hi), y=cubicFiveDigitProduct(row.lo,row.hi);
  assert.deepEqual([x.terminalPrimes,x.weightedSuffixPairs,x.shortPrefixResidues,x.decodedFactorizations,x.fixed],[row.terminalPrimes,row.suffixPairs,row.shortPrefixResidues,row.decodedFactorizations,row.fixed]);
  assert.deepEqual([y.terminalPrimes,y.weightedSuffixPairs,y.smallCofactors,y.fullSuffixMatches,y.completePrefixDecodes,y.fixed],[row.terminalPrimes,row.suffixPairs,row.smallCofactors,row.fullSuffixMatches,row.completePrefixDecodes,row.fixed]);
  for(const key of Object.keys(sums))sums[key]+=row[key];
  next=row.hi+1;
}
assert.equal(next,saved.hi+1);
assert.deepEqual(sums,saved.totals);
console.log(JSON.stringify(sums,null,2));
