const maxExponent=25;
const bound=2**maxExponent;
let row0=1, row1=0, row2=0, row3=0;
let sum0=0, sum1=0, sum2=0, sum3=0;
const data=[];
for(let t=0, next=1, r=0;t<=bound;t++){
  if(t===next) {
    const words=[row0^1,row1,row2,row3], sums=[sum0,sum1,sum2,sum3];
    let j=0;
    while(j<128&&!((words[j>>>5] >>> (j%32))&1)) j++;
    if(j===128) throw Error("increase tested prefix");
    const blackParity=(sums[(j-1)>>>5]>>>((j-1)%32))&1;
    data.push({r,lag:t,first:j,precedingWhiteParity:(t%2)^blackParity});
    next*=2;r++;
  }
  sum0^=row0;sum1^=row1;sum2^=row2;sum3^=row3;
  row3^=((row3<<1)|(row2>>>31))|((row3<<2)|(row2>>>30));
  row2^=((row2<<1)|(row1>>>31))|((row2<<2)|(row1>>>30));
  row1^=((row1<<1)|(row0>>>31))|((row1<<2)|(row0>>>30));
  row0^=(row0<<1)|(row0<<2);
}
for(let r=0;r+1<data.length;r++){
  const a=data[r],b=data[r+1];
  if((b.first===a.first+1)!==Boolean(a.precedingWhiteParity)) throw Error("single-step parity criterion");
  if(b.first===a.first+1) for(let u=0;u<a.lag&&r+1+u<data.length;u++)
    if(data[r+1+u].first<b.first+2*u) throw Error("post-jump degree bound");
}
console.log(JSON.stringify(data,null,2));
