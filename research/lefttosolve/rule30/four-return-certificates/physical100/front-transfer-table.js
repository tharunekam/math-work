'use strict';
function transfer(w,pat,x) {
  const mask=(1<<w)-1;
  let out=0,weight=1;
  for(let i=0;i<8;i++){
    out+=Math.min(2,x>>>(w-2))*weight;weight*=3;
    const d=pat%3;pat=(pat/3)|0;
    x=(x^((x<<1)|(x<<2)|(d===2 ? 3 : d)))&mask;
  }
  return [out,x];
}
function codePerm(code,x,depth=4) {
  let z=x;
  for(let j=0;j<depth;j++){
    const prefix=x&((1<<j)-1);
    z^=((code>>>((1<<j)-1+prefix))&1)<<j;
  }
  return z;
}
function groupProduct(g,f) {
  // Return the code of g after f. Each output bit has form x_j XOR
  // a Boolean function of the j lower input bits.
  let out=0;
  for(let j=0;j<4;j++)for(let x=0;x<1<<j;x++)
    out|=((codePerm(g,codePerm(f,x))>>>j)&1)<<((1<<j)-1+x);
  return out;
}
function environment(times) {
  const words=new Set;
  for(let pat=0;pat<3**8;pat++)for(let x=0;x<16;x++)words.add(transfer(4,pat,x)[0]);
  const alphabet=[...words].sort((a,b)=>a-b),id=new Int16Array(3**8).fill(-1);
  if(alphabet.length!==662)throw Error('physical word count');
  alphabet.forEach((w,i)=>{id[w]=i;});
  const wide=new Uint32Array(256*662),small=new Uint32Array(16*662),compose=new Uint16Array(128*662);
  for(let i=0;i<alphabet.length;i++){
    const w=alphabet[i];
    for(let x=0;x<256;x++){
      const [out,y]=transfer(8,w,x);
      if(id[out]<0)throw Error('eight-site word outside the alphabet');
      wide[i*256+x]=id[out]*256+y;
    }
    let g=0;
    for(let x=0;x<16;x++){
      const [out,y]=transfer(4,w,x);
      if(id[out]<0)throw Error('four-site word outside the alphabet');
      small[i*16+x]=id[out]*128+y;
    }
    for(let j=0;j<4;j++)for(let x=0;x<1<<j;x++)
      g|=((small[i*16+x]>>>j)&1)<<((1<<j)-1+x);
    for(let x=0;x<16;x++)if(codePerm(g,x)!==(small[i*16+x]&15))throw Error('unitriangular code');
    for(let f=0;f<128;f++)compose[i*128+f]=groupProduct(g,f);
  }
  const flow=new Uint16Array(1<<23),low=new Map,want=new Set(times.map(t=>Math.floor(t/8)%(1<<23)));
  let a=1,b=0;
  for(let t=0;t<flow.length;t++){
    if(want.has(t))low.set(t,[a>>>0,b>>>0]);
    let pat=0,weight=1;
    for(let j=0;j<8;j++){
      pat+=weight*Math.min(2,b>>>30);weight*=3;
      b^=(b<<1)|(b<<2)|(a>>>30)|(a>>>31);a^=(a<<1)|(a<<2);
    }
    if(id[pat]<0)throw Error('clock output');flow[t]=id[pat];
  }
  if(a!==1||b!==0)throw Error('low spine period');
  return {wide,small,compose,flow,low};
}

if(typeof module!=='undefined')module.exports={environment,codePerm};
