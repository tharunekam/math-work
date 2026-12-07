"use strict";
const ps=[2,3,5,7,11,13,17,19],n=ps.length,N=1<<n;
function gcd(a,b){while(b)[a,b]=[b,a%b];return a;}
function pc(x){let s=0;for(;x;x&=x-1)s++;return s;}
const prod=[],phi=[],rat=[],pop=[];
for(let i=0;i<N;i++){let a=1n,b=1n;for(let j=0;j<n;j++)if(i&(1<<j)){a*=BigInt(ps[j]);b*=BigInt(ps[j]-1);}prod[i]=a;phi[i]=b;const g=gcd(a,b);rat[i]=[b/g,a/g];pop[i]=pc(i);}
let pairs=0,strictRaw=0,rankComparisons=0,intersectionComparisons=0;
for(let i=0;i<N;i++)for(let j=i+1;j<N;j++){pairs++;const shared=i&j,ia=i&~j,ib=j&~i;
const [u,A]=rat[ia],[v,B]=rat[ib],gg=gcd(u,v),det=u*B-v*A,mag=det<0n?-det:det;
if(mag===0n||mag%gg!==0n||gcd(A,B)!==1n||A*B>gg*prod[ia]*prod[ib])throw Error("reduced spacing");if(A*B<gg*prod[ia]*prod[ib])strictRaw++;
const den=prod[i|j],l=den/prod[i]*phi[i]-den/prod[j]*phi[j];const ll=l<0n?-l:l;
if(ll*prod[shared]*A*B!==den*phi[shared]*mag)throw Error("lcm identity");
if(ll<(1n<<BigInt(Math.max(0,Math.min(pop[i],pop[j])-1))))throw Error("totient 2-adic floor");
for(const S of [0,17,44,81,139,170,209,255]){const di=i^S,dj=j^S,t=di&dj,k=Math.min(pop[di],pop[dj]);const y=prod[di]>prod[dj]?prod[di]:prod[dj];
if(k===0)continue;const del1=pc(S&~i),del2=pc(S&~j);const A1=Math.min(k,del1),B1=Math.min(k,del2);
const e=k-Math.abs(A1-B1);if(4n*y*y*gg<(1n<<BigInt(e))*A*B)throw Error("rank packing");rankComparisons++;}}
const cubeN=1<<6;for(let y=0;y<cubeN;y++)for(let z=0;z<cubeN;z++)for(let j=1;j<=3;j++){const diff=y^z,d=pc(diff);
for(let x=0;x<cubeN;x++){if(pc(x^y)>j||pc(x^z)>j)continue;const center=(y&~diff)|(x&diff);if(pc(x^center)>j-Math.ceil(d/2))throw Error("ball cover");intersectionComparisons++;}}
console.log(JSON.stringify({primes:n,squarefreeLabels:N,distinctMaskPairs:pairs,strictReductionsFromRawPrivateHeight:strictRaw,rankPackingChecks:rankComparisons,hammingIntersectionMemberships:intersectionComparisons,exact:true},null,2));
