"use strict";
const primes=[3,5,7,11,13,17,19,23,29,31,37,41],n=primes.length,masks=1<<n;
const ratio=[],mass=[],counts=[],hit=[];
const on=(m,i)=>(m&(1<<i))!==0;const choose=(c,k)=>{if(k>c)return 0n;let a=1n;for(let j=1;j<=k;j++)a=a*BigInt(c+1-j)/BigInt(j);return a;};
const fact=k=>{let f=1n;for(let i=2;i<=k;i++)f*=BigInt(i);return f;};
for(let m=0;m<masks;m++){let a=1n,b=1n,w=1n;const c=[0,0,0];for(let i=0;i<n;i++){const q=BigInt(primes[i]);if(on(m,i)){a*=q-1n;b*=q;c[i>>2]++;}else w*=q-1n;}ratio.push([a,b]);mass.push(w);counts.push(c);hit.push(18n*b<=25n*a&&25n*a<20n*b);}
let markPatterns=0,allComparisons=0,nonzeroComparisons=0,maxOrder=0,pivotDyadClasses=new Set();
for(let i=0;i<=3;i++)for(let j=0;j<=3;j++)for(let k=0;k<=3;k++){const degrees=[i,j,k];if(i+j+k===0||i+j+k>5)continue;const mult=fact(i)*fact(j)*fact(k);let ordinary=0n,palm=0n;
for(let m=0;m<masks;m++)if(hit[m])ordinary+=mass[m]*mult*choose(counts[m][0],i)*choose(counts[m][1],j)*choose(counts[m][2],k);
for(let forced=1;forced<masks;forced++){if(!counts[forced].every((v,b)=>v===degrees[b]))continue;markPatterns++;let oddsDen=1n,pivot=-1;
for(let q=0;q<n;q++)if(on(forced,q)){oddsDen*=BigInt(primes[q]-1);if(pivot===-1)pivot=primes[q];}
const rest=(masks-1)^forced;
for(let base=rest;;base=(base-1)&rest){const [a,b]=ratio[base],[c,d]=ratio[forced];const ok=18n*b*d<=25n*a*c&&25n*a*c<20n*b*d;
if(ok){if(mass[base]%oddsDen!==0n)throw Error("odds ratio");palm+=mult*(mass[base]/oddsDen);pivotDyadClasses.add(Math.floor(Math.log2(pivot)));}
if(base===0)break;}}
if(ordinary!==palm)throw Error("factorial mismatch");allComparisons++;if(ordinary>0n)nonzeroComparisons++;maxOrder=Math.max(maxOrder,i+j+k);}
console.log(JSON.stringify({alphabetSize:n,fullMasks:masks,hitMasks:hit.filter(Boolean).length,threeBandFactorialComparisons:allComparisons,nonzeroComparisons,distinctForcedMaskOccurrences:markPatterns,maximumOrder:maxOrder,nonemptyPivotDyadClasses:pivotDyadClasses.size,exact:true},null,2));
