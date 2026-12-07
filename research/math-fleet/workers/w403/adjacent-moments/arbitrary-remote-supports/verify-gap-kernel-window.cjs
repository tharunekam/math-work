'use strict';
const {factorialUnit}=require('./verify-odd-gap-kernels.cjs');
function check(){
 const F=factorialUnit(5),near=[];
 let tested=0;
 for(let A=9;A<=17;A++){
  const K=2**A;
  for(let g=16*(Math.floor(K/256)+1); (A-1)*(g-2)<K+A;g+=16){
    tested++;let u=g;while(!(u%2))u/=2;
    if(F((BigInt(u)<<5n)-1n)!==1 && F(BigInt(K+g-1))===F(BigInt(K-1)))near.push([A,g]);
  }
 }
 if(tested!==75||JSON.stringify(near)!==JSON.stringify([[15,2224]]))throw Error('wrong window');
 for(const ord of [true,false]){
  const K=32768,g=2224,k=ord?K-1:K+g-1,j=ord?K+g-3:K-3;
  const q=Math.min(k,j),d=Math.abs(k-j);
  if(BigInt(q)*(BigInt(q)-1n)<=(1n<<16n)*4n*BigInt(d)||16*d<=q+16)throw Error('paired comparison');
 }
 return {tested,preliminaryExceptions:near,remainingExceptions:[]};
}
module.exports={check};
if(require.main===module)console.log(JSON.stringify(check()));
