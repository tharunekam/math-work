'use strict';
// Independently verify an XOR of even-parity flatness equations. Compute the
// full all-plus convolution modulo 4. For each factor, multiply ALL OTHER
// blocks modulo 2, then test every shifted quotient against the degree set.
function certifies(f,N,degrees){
 function product(skip,mask){
  let a=new Uint8Array(N+1);a[0]=1;
  for(let i=0;i<f.length;i++)if(i!==skip){
   const [w,len]=f[i],b=new Uint8Array(N+1);
   for(let r=0;r<w&&r<=N;r++){let running=0;for(let t=r;t<=N;t+=w){
     running+=a[t];if(t>=len*w)running-=a[t-len*w];b[t]=running&mask;
   }}a=b;
  }
  return a;
 }
 if(!degrees.length||new Set(degrees).size!==degrees.length)return false;
 const q=product(-1,3);let rhs=0;
 for(const n of degrees){if(n<0||n>N||!Number.isInteger(n)||(q[n]&1))return false;rhs^=q[n]>>1;}
 if(rhs!==1)return false;
 const words=1+(N>>5),hit=new Uint32Array(words);
 for(const n of degrees)hit[n>>5]|=1<<(n&31);
 for(let i=0;i<f.length;i++){
  const [w,len]=f[i];if(w>N||len<2)continue;const a=product(i,1),bits=new Uint32Array(words+1);
  for(let k=0;k<a.length;k++)if(a[k])bits[k>>5]|=1<<(k&31);
  for(let j=1;j<len&&j*w<=N;j++){
   const offset=j*w,first=offset>>5,shift=offset&31;let total=0;
   for(let b=first;b<words;b++){
    const k=b-first;let word=bits[k]<<shift;
    if(shift&&k)word|=bits[k-1]>>>(32-shift);
    total^=hit[b]&word;
   }
   total^=total>>>16;total^=total>>>8;total^=total>>>4;if((0x6996>>>(total&15))&1)return false;
  }
 }
 return true;
}
module.exports={certifies};