"use strict";
function check(x){if(!x)throw Error("finite large-intersection check failed");}
const PList=[12,16,20,24,28,32],limit=2*32**3;
const isPrime=new Uint8Array(limit+1);isPrime.fill(1,2);
for(let p=2;p*p<=limit;p++)if(isPrime[p])for(let m=p*p;m<=limit;m+=p)isPrime[m]=0;
const primes=(a,b)=>{let out=[];for(let p=Math.ceil(a);p<=Math.floor(b);p++)if(isPrime[p])out.push(p);return out;};
let gapChecks=0,octavePairs=0,baseFibers=0,positiveLeftFamilies=0;
for(const P of PList){const U=P**3,qList=primes(U/8,U/4),principal=primes(P,2*P),next=primes(U,2*U);
for(let i=1;i<principal.length;i++){const p=principal[i],q=principal[i-1];check(4*P*P*(p-q)>=p*q);gapChecks++;}
for(const p of principal)for(const v of [next[0],next[next.length>>1],next.at(-1)]){baseFibers++;let left=0;const m=3*p;check(p!==3);
for(const q of qList){check(q!==3&&q!==p&&q!==v);check(3*q*v<=U*(v-q)&&U*(v-q)<=8*q*v);check(BigInt(m)*BigInt(q-1)>0n);left++;octavePairs++;}
check(U<=v&&v<=2*U);check(left>=1);positiveLeftFamilies++;}}
let normalizedDyadics=0;for(let j=1;j<=12;j++)for(let i=0;i<2**j;i++){const numerator=8*(1+i),denominator=8*i+5;check(numerator>=denominator&&5*numerator<=8*denominator);normalizedDyadics++;}
console.log(JSON.stringify({bandScales:PList,exactFoundingDyadicNormalizations:normalizedDyadics,withinBandPrimeGapBounds:gapChecks,squarefreePrefixAndFollowingPrimeFibers:baseFibers,disjointAuxiliaryPrimeComparisons:octavePairs,positiveLeftFamilies,exact:true},null,2));
