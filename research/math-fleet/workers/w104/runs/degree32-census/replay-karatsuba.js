function replayPackedCensus(degree,shards,keys){
  if(degree!==32)throw Error("expected a binary degree-32 field");
  const q=4294967296,mask=q-1,lowerMask=65535;
  const byteTable=new Uint16Array(256*256);
  for(let a=0;a<256;a++)for(let b=0;b<256;b++){
    let x=0;for(let k=0;k<8;k++)if(b&(1<<k))x^=a<<k;
    byteTable[(a<<8)|b]=x;
  }
  const cl8=(a,b)=>byteTable[(a<<8)|b];
  function cl16(a,b){
    const l=a&255,h=a>>>8,v=b&255,w=b>>>8,lo=cl8(l,v),hi=cl8(h,w);
    return lo^((cl8(l^h,v^w)^lo^hi)<<8)^(hi<<16);
  }
  function mul(a,b){
    const al=a&lowerMask,ah=a>>>16,bl=b&lowerMask,bh=b>>>16;
    const low=cl16(al,bl),high=cl16(ah,bh),cross=cl16(al^ah,bl^bh)^low^high;
    const h=(high^(cross>>>16))>>>0;
    const r=(h^(h<<1)^(h<<2)^(h<<3)^(h<<5)^(h<<7))>>>0;
    const rem=(h>>>31)^(h>>>30)^(h>>>29)^(h>>>27)^(h>>>25);
    const carry=rem^(rem<<1)^(rem<<2)^(rem<<3)^(rem<<5)^(rem<<7);
    return (low^((cross&lowerMask)<<16)^r^carry)>>>0;
  }
  function power(a,d){
    let z=1;
    while(d){if(d&1)z=mul(z,a);d>>>=1;if(d)a=mul(a,a);}
    return z;
  }
  const primes=[3,5,17,257,65537];
  if(power(2,mask)!==1||primes.some(p=>power(2,mask/p)===1))throw Error("primitive field order check failed");
  const parts=Object.values(shards).map(s=>s.trim().split("\n").slice(1));
  let checks=0;const err=[];
  for(let i=0;i<keys.length;++i){
    const fields=parts[i%8][Math.floor(i/8)].split(",").map(Number);
    let [d,b,x,y,z]=fields;
    if(keys[i]!==d||fields.length!==5||!(0<=x&&x<y&&y<z&&z<q&&b<q&&b>=0)||((x|y|z)&1))throw Error("row mismatched: "+i);
    for(const t of [x,y,z]){if(((power(t,d)^power(t+1,d))>>>0)!==b)err.push([i,d,t]);checks+=2;}
  }
  if(parts.reduce((v,a)=>v+a.length,0)!==keys.length||err.length)throw Error(JSON.stringify(err.slice(0,4)));
  return {degree,rows:keys.length,actual_input_words_replayed:checks,primitive_order:mask,
    primitive_factorization:primes,primitive_quotient_powers:primes.map(p=>power(2,mask/p)),
    comparison:"all packed powers match the archived derivative outputs",method:"carryless 8-bit multiplication tables, two Karatsuba levels and direct polynomial-relation folding"};
}
const fs=require('fs'),path=require('path');
const [keys,dir]=process.argv.slice(2);
if(!keys||!dir)throw Error("usage: node replay-karatsuba.js negative-keys.txt words/");
const shards=Object.fromEntries(Array.from({length:8},(_,i)=>[i,fs.readFileSync(path.join(dir,"witnesses-"+i+".csv"),"utf8")]));
console.log(JSON.stringify(replayPackedCensus(32,shards,fs.readFileSync(keys,"utf8").trim().split(/\s+/).map(Number)),null,2));
