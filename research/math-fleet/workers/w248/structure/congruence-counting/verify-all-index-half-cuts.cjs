'use strict';
const {mul,power,c3,layers}=require('./verify-extremal-first-spheres.cjs');
const id=[1n,0n,0n,1n],R=[1n,1n,0n,1n],M=mul(c3,c3),H=[4n,1n,1n,1n],Z=[7n,3n,2n,1n];
const inv=x=>[x[3],-x[1],-x[2],x[0]],sc=(n,x)=>x.map(a=>n*a),eq=(x,y)=>x.every((v,i)=>v===y[i]),tr=x=>x[0]+x[3];
const must=(v,msg)=>{if(!v)throw Error(msg);};
function examples(){
 must(eq(mul(M,H),mul(H,M))&&eq(mul(mul(H,R),H),sc(3n,Z)),'degree-three transport');
 const out=[];let count=0;
 for(let s=0;s<=36;s++){
  const A=power(M,s),baseP=mul(R,A),baseQ=mul(Z,A),W0=mul(baseP,baseQ),n=tr(mul(baseP,H))/3n;
  must(n===2n*A[0]&&tr(mul(A,power(R,3)))===n,'nearby index-one word');
  must(tr(W0)===3n*n*n-2n,'index three');
  for(let u=0;u<=s;u++){
   const C=power(M,u),D=power(M,s-u),p=mul(mul(C,R),D),q=mul(mul(C,Z),D);
   must(eq(mul(p,q),mul(mul(C,W0),inv(C))),'merged gaps determine full conjugacy');
   must(eq(mul(mul(H,p),H),sc(3n,q))&&tr(mul(p,H))===3n*n,'same modulus');
   must(q.every((v,i)=>v+inv(p)[i]===n*H[i]),'integer half-cut');count++;
  }
  if(s<=4)out.push(String(n));
 }
 const physical=layers(218,19,false),inf=[1,3,6,10,16];
 while(inf.length<=19)inf.push(inf.at(-1)+inf.at(-2));
 must(physical.every((v,i)=>v===inf[i]-(i===19?171:0)),'distinct true first rank');
 return {mergedNonunitCuts:count,firstLevels:out,level218FirstProjectiveLoss:171};
}
function main(){return examples();}
if(require.main===module)console.log(JSON.stringify(main()));
module.exports={main};
