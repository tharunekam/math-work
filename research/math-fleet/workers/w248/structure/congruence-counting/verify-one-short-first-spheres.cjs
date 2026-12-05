'use strict';
const {mul,power,c2,c3,layers}=require('./verify-extremal-first-spheres.cjs');
function singleAnomaly(){
 const den=10n**9n,al=1348092734n,au=al+1n;
 const low=[0n],high=[0n];
 for(let k=1;k<=5;k++){
  let l=den,h=8n*den;while(h-l>1n){const m=(l+h)/2n;if(m*m-BigInt(k)*den*m-den*den<=0n)l=m;else h=m;}
  low.push(l);high.push(h);
 }
 const x=low[3],y=high[3],num=2n*x*x+2n*x*den,div=y*y+den*den;
 if(num<=2n*div||10000n*num*den**3n<=9741n*div*au**3n||9741n*(86n**2n-2n)<=9735n*86n**2n||9735n**2n<=947n*100000n)throw Error('one-short lower bound');
 for(const list of [[1],[5],[2,2,2,2],[4,4],[2,4]]){
  let num=1n,div=1n;for(const k of list){num*=high[k]*den**BigInt(k);div*=al**BigInt(k+1);}
  if(1000n*num>=947n*div)throw Error('defect comparison '+list);
 }
 for(const k of [2n,3n])for(const l of [2n,3n]){
  const frob=(k*l-1n)**2n+k*k+l*l+1n;
  if(100n*frob*den**4n>=81n*(low[Number(k)]*low[Number(l)])**2n)throw Error('unaligned signs');
 }
 for(let j=2;j<=20;j++){
  const r=2*j-1,U=mul(c2,power(c3,r)),n=U[0]+U[3];let a=0n,b=1n;
  for(let d=0;d<=r;d++){
   const T=mul(mul(c2,power(c3,r+d)),mul(c2,power(c3,r-d))),delta=T[0]+T[3]-(n*n-2n);
   if(delta!==(d%2?1n:-1n)*a*a)throw Error('trace gap');
   [a,b]=[b,3n*b+a];
  }
 }
 const levels=[];
 for(const j of [2,3]){
  const U=mul(c2,power(c3,2*j-1)),n=Number(U[0]+U[3]),L=8*j-1,entry={n,L};
  for(const signed of [false,true]){
   const inf=signed?[1,4,11,20,32]:[1,3,6,10,16];while(inf.length<=L)inf.push(inf.at(-1)+inf.at(-2));
   const finite=layers(n,L,signed);if(finite.some((v,k)=>v!==inf[k]-(k===L?L*(signed?2:1):0)))throw Error('physical first correction');
   entry[signed?'signed':'projective']=[inf[L],finite[L]];
  }
  levels.push(entry);
 }
 return levels;
}
console.log(JSON.stringify(singleAnomaly()));
