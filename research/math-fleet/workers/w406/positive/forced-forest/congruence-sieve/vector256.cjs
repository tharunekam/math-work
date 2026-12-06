"use strict";

const packed=0x808e08a8c577a4b85f68e84a7d88f02ec92fcf63aca8fe296f446990e0cf89aec96fb4989ee9ee4e7598d06e4a2dc37bbc883faa6d4861a0c00f0aaccd6784f8de6aec426da8b0afcb2bc7738ce87f2b6b4c79b0a04e8baac17f94d81febea4665b890ef4829cb6b9cc8bea869407180n;
const mask64=(1n<<64n)-1n;
function code(r){return Number((packed>>BigInt(7*(r>>1)))&127n);}
function rotate(bits,j){
  const n=BigInt(j);
  return ((bits<<n)|(bits>>(64n-n)))&mask64;
}
function avoids256(xs) {
  let plus=1n,minus=0n;
  const target=1n<<BigInt(code(171)&63);
  for(const x of xs){
    const r=Number(BigInt(x)%256n);if(!(r&1))continue;
    const t=code(r),j=t&63,p=rotate(plus,j),m=rotate(minus,j);
    plus|=(t&64)?m:p;minus|=(t&64)?p:m;
    if((minus&target)!==0n)return false;
  }
  return true;
}
function exhaustive(){
  for(let a=1;a<256;a+=2)for(let b=1;b<256;b+=2){
    const c=code(a),d=code(b);
    if(code(a*b%256)!==((c^d)&64|(c+d)&63))throw Error("incorrect discrete-log product");
  }
  if(code(171)!==93||code(1)!==0)throw Error("incorrect distinguished residue");
  return 16384;
}
module.exports={avoids256,exhaustive};