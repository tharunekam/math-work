'use strict';
function census(limit,bits=22) {
 const mod=2**bits,J=new Uint32Array(mod);J[0]=1;
 for(let i=1;i<mod;i++)J[i]=i%2?J[i-1]*i%mod:J[i-1];
 function L(u){
  let n=u-1,unit=1;
  while(n){unit=unit*J[n%mod]%mod;n=Math.floor(n/2);}
  n=u%mod;for(let i=1;i<=bits;i++){n=2*n%mod;unit=unit*J[(n+mod-1)%mod]%mod;}
  return unit;
 }
 function low(x){if(x===0)return bits;let v=0;while(x%2===0){x/=2;v++;}return v;}
 const L1=L(1),table=[],uncertain=[];let checks=0;
 for(let u=1;u<=limit;u+=2){
  const word=L(u),b=1+low(word-1),h=(u===1?0:32-Math.clz32(u-1));
  if(b>bits){uncertain.push({u,reason:'diagonal'});continue;}
  const ss=new Set();
  if(word%4===3 && (u===1||2*u>18))ss.add(1);
  for(let s=2;s<=b-2;s++)if(2**s*u>18)ss.add(s);
  for(let ell=Math.max(1,h);ell<h+b-1;ell++){
    checks++;
    const v=2**ell+u,w=low(L(v)-L1);
    const cap=Number(((1n<<BigInt(ell+1))+BigInt(u)-1n)/BigInt(u))+1-ell;
    if(w===bits && cap>=bits)uncertain.push({u,ell,reason:'cross',cap});
    const top=w===bits?cap:w-1;
    for(let s=2;s<=Math.min(top,cap);s++){
     const A=s+ell,K=1n<<BigInt(A),g=BigInt(u)<<BigInt(s);
     if(A<4||K<=g||g<=18n||K<=256n||BigInt(A-1)*(g-2n)>=K+BigInt(A))continue;
     ss.add(s);
    }
  }
  table.push({u,firstFailingPrecision:b,exponents:[...ss].sort((a,b)=>a-b)});
 }
 return {limit,bits,oneLimit:L1,nearShifts:checks,unresolvedPrecision:uncertain,table};
}
module.exports={census};
if(require.main===module){const a=census(65535);console.log(JSON.stringify(a));}
