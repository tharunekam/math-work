"use strict";

// Each subset value is an exact integer lower bound in units of 2^exponent.
// Rescaling the preceding layer rounds down. All following operations on its
// entries use nonnegative integer coefficients and stay below 2^52.
let workspace=null,workspaceOrder=0;
function makePermanentLower(n){
  if(!Number.isInteger(n)||n<2||n>27)throw Error("supported order 2 to 27");
  if(workspace&&workspaceOrder===n)return workspace;
  const size=2**n,last=size-1,top=Math.ceil(n/2);
  const values=new Float64Array(size),reverse16=new Uint16Array(65536);
  for(let i=1;i<65536;i++)reverse16[i]=(reverse16[i>>>1]>>>1)|((i&1)<<15);
  function reverse(x){return (((reverse16[x&65535]<<16)|reverse16[x>>>16])>>>(32-n));}
  function next(mask){const bit=mask&-mask,high=mask+bit;return high+Math.floor(((mask^high)>>>2)/bit);}
  workspaceOrder=n;
  workspace=function permanentLower(f){
    if(f.length!==n||f[0]!==0||new Set(f).size!==n||!f.every(x=>Number.isInteger(x)&&x>=0&&x<n))throw Error("invalid labels");
    let largest=1,exponent=0;
    values[0]=1;
    for(let k=1;k<=top;k++){
      let scale=1;
      while(BigInt(Math.floor(largest/scale))*BigInt(k*(n-1))>2n**52n){scale*=2;exponent++;}
      if(scale>1){
        if(k===1)throw Error("invalid initial scale");
        for(let mask=2**(k-1)-1;mask<size;mask=next(mask))values[mask]=Math.floor(values[mask]/scale);
      }
      const row=Array.from({length:n},(_,j)=>f[Math.abs(k-1-j)]);largest=0;
      for(let mask=2**k-1;mask<size;mask=next(mask)){
        let sum=0;
        for(let tail=mask;tail;tail&=tail-1){
          const bit=tail&-tail;sum+=row[31-Math.clz32(bit)]*values[mask^bit];
        }
        values[mask]=sum;if(sum>largest)largest=sum;
      }
    }
    let sum=0n;
    for(let mask=2**top-1;mask<size;mask=next(mask)){
      const partner=reverse(last^mask);if(n%2===0&&partner<mask)continue;
      const term=BigInt(values[mask])*BigInt(values[partner]);sum+=n%2===0&&mask!==partner?2n*term:term;
    }
    return sum<<(2n*BigInt(exponent));
  };
  return workspace;
}
module.exports={makePermanentLower};
