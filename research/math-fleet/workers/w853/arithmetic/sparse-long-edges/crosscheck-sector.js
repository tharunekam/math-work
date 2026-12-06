"use strict";
const {start}=require('./long-sector-dp');
function inventory(n) {
 const p=Array.from({length:2**n},()=>new Map());p[0].set(0,1n);
 const pop=new Uint8Array(p.length);
 for(let mask=1;mask<p.length;mask++){
  pop[mask]=pop[mask&(mask-1)]+1;
  const i=pop[mask]-1;
  for(let u=mask;u;u&=u-1){
   const bit=u&-u,j=31-Math.clz32(bit),d=Math.abs(i-j);
   if(!d)continue;
   const off=d===1?n+1:d===2?1:0,w=BigInt(d<3?1:d);
   for(const [k,v] of p[mask^bit])p[mask].set(k+off,(p[mask].get(k+off)||0n)+v*w);
  }
 }
 const out=Array.from({length:n+1},()=>[0n,0n]);
 for(const [k,v]of p.at(-1)){
  const i=Math.floor(k/(n+1)),j=k%(n+1),r=n-i-j;
  out[r][0]+=v<<BigInt(i);out[r][1]+=v<<BigInt(j);
 }
 return out;
}
function check(R=4,N=13){
 const x=start(R);let tested=0;
 for(let n=1;n<=N;n++){
  const got=x.step(),want=inventory(n);
  for(let r=0;r<=R;r++){
   const expected=want[r]||[0n,0n];
   if(expected.some((v,j)=>v!==got[r][j]))throw Error("mismatch "+n+","+r);
   tested+=2;
  }
 }
 return {R,N,tested,states:x.states,edges:x.edges};
}
module.exports={check};
if(require.main===module)console.log(JSON.stringify(check()));
