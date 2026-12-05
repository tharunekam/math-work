const fs=require("node:fs"),path=require("node:path");
function replayPackedCensus(degree,shards,keys){
  if(![26,28].includes(degree))throw Error("supported degrees are 26 and 28");
  const half=degree/2, q=2**degree, mask=q-1, lowerMask=2**half-1;
  const byteTable=new Uint16Array(128*128);
  for(let a=0;a<128;a++)for(let b=0;b<128;b++){
    let x=0;for(let k=0;k<7;k++)if(b&(1<<k))x^=a<<k;
    byteTable[(a<<7)|b]=x;
  }
  const cl7=(a,b)=>byteTable[(a<<7)|b];
  function cl14(a,b){
    const l=a&127,h=a>>>7,v=b&127,w=b>>>7,lo=cl7(l,v),hi=cl7(h,w);
    return lo^((cl7(l^h,v^w)^lo^hi)<<7)^(hi<<14);
  }
  const reduceHigh=degree===26?(h=>(h^(h<<1)^(h<<2)^(h<<6))>>>0):(h=>(h^(h<<3))>>>0);
  function mul(a,b){
    const al=a&lowerMask,ah=a>>>half,bl=b&lowerMask,bh=b>>>half;
    const low=cl14(al,bl),high=cl14(ah,bh),cross=cl14(al^ah,bl^bh)^low^high;
    const overflow=high^(cross>>>half);
    const first=(low^((cross&lowerMask)<<half)^reduceHigh(overflow))>>>0;
    return (first&mask)^reduceHigh(first>>>degree);
  }
  function power(a,d){
    let z=1;
    while(d){if(d&1)z=mul(z,a);d>>>=1;if(d)a=mul(a,a);}
    return z;
  }
  const primes=degree===26?[3,2731,8191]:[3,5,29,43,113,127];
  if(power(2,mask)!==1||primes.some(p=>power(2,mask/p)===1))throw Error("primitive field order check failed");
  const parts=Object.values(shards).map(s=>s.trim().split("\n").slice(1));
  let checks=0;const err=[];
  for(let i=0;i<keys.length;++i){
    const fields=parts[i%8][Math.floor(i/8)].split(",").map(Number);
    let [d,b,x,y,z]=fields;
    if(keys[i]!==d||fields.length!==5||!(0<=x&&x<y&&y<z&&z<q&&b<q&&b>=0)||((x|y|z)&1))throw Error("row mismatched: "+i);
    for(const t of [x,y,z]){if((power(t,d)^power(t+1,d))!==b)err.push([i,d,t]);checks+=2;}
  }
  if(parts.reduce((v,a)=>v+a.length,0)!==keys.length||err.length)throw Error(JSON.stringify(err.slice(0,4)));
  return {degree,rows:keys.length,actual_input_words_replayed:checks,primitive_order:mask,
    primitive_factorization:primes,primitive_quotient_powers:primes.map(p=>power(2,mask/p)),
    comparison:"all packed powers match the archived derivative outputs",method:"carryless 7-bit multiplication tables, two Karatsuba levels and direct polynomial-relation folding"};
}
const [dir, keyfile, degree]=process.argv.slice(2);
const keys=fs.readFileSync(keyfile,"utf8").trim().split(/\s+/).map(Number);
const shards=Object.fromEntries(Array.from({length:8},(_,s)=>[s,fs.readFileSync(path.join(dir,"witnesses-"+s+".csv"),"utf8")]));
console.log(JSON.stringify(replayPackedCensus(Number(degree),shards,keys)));
