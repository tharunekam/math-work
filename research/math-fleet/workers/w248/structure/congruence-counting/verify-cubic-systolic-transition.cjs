'use strict';
const {mul,power,c2,c3,layers}=require('./verify-extremal-first-spheres.cjs');
const must=(x,k)=>{if(!x)throw Error(k);},Q=10n**12n;
function constants(){
 const lo=[],hi=[];
 for(let k=1n;k<=6n;k++){
  let l=Q,h=9n*Q;while(h-l>1n){const t=(l+h)/2n;if(t*t-k*t*Q<=Q*Q)l=t;else h=t;}
  lo[Number(k)]=l;hi[Number(k)]=h;
 }
 const al=1348092734578n,au=al+1n;
 must(al**4n<lo[3]*Q**3n&&au**4n>hi[3]*Q**3n,'alpha');
 must(851n**100n*au**54n<1000n**100n*Q**54n,'0.54 cutoff');
 const ceil=(a,b)=>(a+b-1n)/b,fu=k=>ceil(hi[k]*Q**BigInt(k+1),al**BigInt(k+1));
 for(const [k,m] of [[1,2],[5,2],[2,12],[4,4],[6,1]]){
  must(1000n*fu(k)**BigInt(m)<851n*Q**BigInt(m),'digit budget');
 }
 for(let k=1n;k<=5n;k++)for(let j=1n;j<=5n;j++){
  const v=(k*j-1n)**2n+k*k+j*j+1n,h=2n*(k+j+2n);
  must(v*1000n**2n*Q**h<851n**2n*al**h,'same sign join');
 }
 const xl=lo[3]-ceil(hi[3]**2n*Q,Q**2n+lo[3]**2n),xu=hi[3]-lo[3]**2n*Q/(Q**2n+hi[3]**2n);
 const rl=xl*Q**3n/au**3n,ru=ceil(xu*Q**3n,al**3n);
 must(ru**6000n*au**525n<Q**6525n&&rl**6000n*al**526n>Q**6526n,'cubic transition');
 must(fu(2)**40000n*au**1968n<Q**41968n&&fu(4)**200n*au**33n<Q**233n,'additional group loss');
 must(92n*lo[3]**2n>1000n*Q**2n&&xl>238n*Q/100n&&xu<239n*Q/100n,'uniqueness constants');
 const X=238n,Y=39n,T=92n;
 must(X*(1000n-4n*T)>3n*1000n*Y,'gap separation');
 return {joinTypes:25,transitionOpenBounds:['0.525','0.526']};
}
function cases(){
 const trace=w=>w[0]+w[3],block=g=>mul(c2,power(c3,g)),Z=Array.from({length:101},(_,i)=>block(i));
 let test=0;for(let m=0;m<=100;m++){
  const seen=new Set();for(let u=0;3*u<=m;u++)for(let v=u;2*v<=m-u;v++){
   const w=m-u-v,n=trace(mul(mul(Z[u],Z[v]),Z[w])).toString();must(!seen.has(n),'unordered gaps repeat');seen.add(n);test++;
  }
 }
 const levels=[];
 for(const [u,v,w,expected] of [[0,1,2,84],[0,1,1,34],[0,0,2,68]]){
  const n=Number(trace(mul(mul(Z[u],Z[v]),Z[w]))),r=9+4*(u+v+w),sizes=layers(n,r,true),inf=[1,4,11,20,32];
  while(inf.length<=r)inf.push(inf.at(-1)+inf.at(-2));
  must(sizes.every((v,i)=>v===inf[i]-(i===r?expected:0)),'first physical loss');
  levels.push({n,r,signedSphere:sizes[r],signedLoss:expected});
 }
 return {unorderedTriples:test,physicalLevels:levels};
}
function main(){return {checks:constants(),cases:cases()};}
if(require.main===module)console.log(JSON.stringify(main()));
module.exports={main};
