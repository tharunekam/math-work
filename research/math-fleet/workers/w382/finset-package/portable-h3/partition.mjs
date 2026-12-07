/** Split the five physical parity streams at exact profile boundaries. */
export function partition(packed,blockSize=64) {
  const abc='ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789-_',digits=[...packed.data].map(c=>abc.indexOf(c));
  if(digits.some(x=>x<0))throw Error('invalid symbol');
  const at=i=>digits[Math.floor(i/6)]>>(i%6)&1;
  let pos=0;
  function read(n){let x=0;for(let i=0;i<n;i++){if(pos>=packed.bits)throw Error('truncated');x+=at(pos++)*2**i;}return x;}
  function gamma(){let n=0;while(!read(1))if(++n>48)throw Error('invalid gamma');return 2**n+read(n);}
  function choose(n,k){if(k>n)return 0;let r=1;for(let i=1;i<=k;i++)r=r*(n-i+1)/i;return Math.round(r);}
  const result=[];
  for(const f of packed.families) {
    if(pos!==f.bitOffset)throw Error('wrong offset');
    const l=Math.floor((23+f.p)/2),r=Math.floor((22+f.p)/2);let prior=0;const batches=[];
    for(let i=0;i<f.rows;i+=blockSize){
      const before=prior,start=pos,n=Math.min(blockSize,f.rows-i), raw=[];
      for(let j=0;j<n;j++){
        prior+=gamma();const missing=gamma()-1+l-r,possible=choose(l,missing);
        if(!possible)throw Error('invalid missing range');const rank=read(Math.ceil(Math.log2(possible))), local=gamma()-1;
        if(rank>=possible)throw Error('invalid subset');raw.push([prior-1,missing,rank,local]);
      }
      let data='';for(let k=start;k<pos;k+=6){let d=0;for(let j=0;j<6&&k+j<pos;j++)d+=at(k+j)<<j;data+=abc[d];}
      batches.push({prior:before,rows:n,bits:pos-start,data,raw});
    }
    if(pos!==f.bitOffset+f.bits)throw Error('wrong family size');
    result.push({p:f.p,k:f.k,target:23-f.k,batches});
  }
  if(pos!==packed.bits)throw Error('trailing data');return result;
}
