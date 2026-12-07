"use strict";

// Colexicographic ranks are sum_j choose(s_j, j) for sorted set bits s_j,
// starting j at 1. Only two adjacent subset sizes are needed at a time.
let cached=null, cachedOrder=0, cachedBits=0;
function makeColexLower(n,bits=52){
  if(bits!==52&&bits!==32)throw Error("use 32- or 52-bit integer layers");
  if(!Number.isInteger(n)||n<2||n>29)throw Error("supported order 2 through 29");
  if(cached&&cachedOrder===n&&cachedBits===bits)return cached;
  const size=2**n,full=size-1,top=Math.ceil(n/2),stride=n+1;
  const choose=new Uint32Array((n+1)*(top+1));
  for(let c=0;c<=n;c++)choose[c]=1;
  for(let j=1;j<=top;j++)for(let c=j;c<=n;c++)
    choose[j*stride+c]=choose[j*stride+c-1]+choose[(j-1)*stride+c-1];
  const capacity=choose[top*stride+n];
  const Layer=bits===32?Uint32Array:Float64Array;
  const limit=bits===32?0xffffffffn:2n**52n;
  const even=new Layer(capacity),odd=new Layer(capacity);
  const reverse16=new Uint16Array(65536);
  for(let i=1;i<65536;i++)reverse16[i]=(reverse16[i>>>1]>>>1)|((i&1)<<15);
  function reverse(x){return (((reverse16[x&65535]<<16)|reverse16[x>>>16])>>>(32-n));}
  function next(x){const b=x&-x,y=x+b;return y+Math.floor(((x^y)>>>2)/b);}
  function rank(mask,k){
    let r=0;for(let j=k;j>0;j--){const c=31-Math.clz32(mask);r+=choose[j*stride+c];mask^=1<<c;}
    return r;
  }
  cachedOrder=n;cachedBits=bits;
  cached=function lower(f){
    if(f.length!==n||f[0]!==0||new Set(f).size!==n||!f.every(x=>Number.isInteger(x)&&x>=0&&x<n))throw Error("invalid labels");
    let lastMax=1,exponent=0,prev=even,current=odd;prev[0]=1;
    for(let k=1;k<=top;k++){
      let scale=1;
      while(BigInt(Math.floor(lastMax/scale))*BigInt(k*(n-1))>limit){scale*=2;exponent++;}
      if(scale>1)for(let r=0;r<choose[(k-1)*stride+n];r++)prev[r]=Math.floor(prev[r]/scale);
      const row=Array.from({length:n},(_,c)=>f[Math.abs(k-1-c)]);lastMax=0;
      let count=0;
      for(let mask=2**k-1;mask<size;mask=next(mask)){
        let bits=mask,j=k,c=31-Math.clz32(bits),pred=count-choose[j*stride+c],sum=0;
        while(true){
          sum+=row[c]*prev[pred];bits^=1<<c;if(bits===0)break;
          const b=31-Math.clz32(bits);j--;
          pred+=choose[j*stride+c]-choose[j*stride+b];c=b;
        }
        current[count++]=sum;if(sum>lastMax)lastMax=sum;
      }
      if(count!==choose[k*stride+n])throw Error("layer coverage");
      [prev,current]=[current,prev];
    }
    const other=n%2?current:prev;let answer=0n,count=0;
    for(let mask=2**top-1;mask<size;mask=next(mask),count++){
      const partner=reverse(full^mask);if(n%2===0&&partner<mask)continue;
      const term=BigInt(prev[count])*BigInt(other[rank(partner,n-top)]);
      answer+=n%2===0&&partner!==mask?2n*term:term;
    }
    return answer<<(2n*BigInt(exponent));
  };
  return cached;
}
module.exports={makeColexLower};
