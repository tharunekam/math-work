'use strict';
const t=21,p=31789n,q=50n,h=p-q,v=[1000000000000,6460317288910,20882226505321,44994473236923,72597828658811,93435617658679,99931116045751,91615965007418,73909083066519,53584131757214,35331229606067,21163238005899,11362744321561,5356335163081,2166327375872,734285156291,203440043817,44714138000,7484254319,895243508,68126949,2477938].map(BigInt),den=p*h**BigInt(t+1);
function choose(n,k){let r=1n;for(let i=1;i<=k;i++)r=r*BigInt(n+1-i)/BigInt(i);return r;}
function moment(){
 const S=[q*q*h**BigInt(t)];let E=[1n];
 for(let j=1;j<=t;j++){
  if(j>1){const out=Array(j).fill(0n);for(let i=0;i<j;i++)out[i]=BigInt(i+1)*(E[i]||0n)+BigInt(j-i)*(E[i-1]||0n);E=out;}
  let weighted=0n;for(let i=0;i<j;i++)weighted+=E[i]*q**BigInt(i+2)*p**BigInt(j-1-i);
  S.push(p*h**BigInt(t-j)*weighted);
 }
 let gap=10n**9n;
 for(let j=0;j<=t;j++){
  let c=0n;for(let i=0;i<=t-j;i++)c+=v[i]*choose(t-i,j)*S[t-i-j];
  const target=v[j]*den;if(c>=target)throw Error('moment coefficient '+j);const rg=10n**9n*(target-c)/target;if(rg<gap)gap=rg;
 }
 const a=645486n,b=100000n,K=60n;let fact=1n;for(let i=1n;i<=K;i++)fact*=i;
 let term=fact*b**K,sum=term;for(let i=1n;i<=K;i++){term=term*a/(b*i);sum+=term;}
 if(q*sum<=p*fact*b**K)throw Error('log base');
 return {moment:t,base:'31789/50',logUpper:'6.45486',coefficientMarginPPB:gap.toString()};
}
function cases(){
 // Uniform bound exponent: (6.45486/2)c-21+(27/2)theta for all compact rational targets.
 for(const [c,theta,goal] of [[68165n,0n,9999n],[68000n,30n,9900n],[67800n,80n,9920n],[67500n,150n,9900n]]){
  const lhs=645486n*c+2700000n*theta-42n*100000n*10000n;
  if(lhs>=2n*100000n*goal)throw Error('exponent '+c);
 }
}
cases();console.log(JSON.stringify(moment()));
