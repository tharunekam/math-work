"use strict";
// Pure JavaScript transport verification; no network, filesystem, credentials or mutation.
function w51Sha256(bytes) {
  const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];
  const H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];
  const data=Array.from(bytes); const bitLength=data.length*8;
  data.push(128); while(data.length%64!==56)data.push(0);
  const high=Math.floor(bitLength/0x100000000), low=bitLength>>>0;
  for(const n of [high,low])for(let shift=24;shift>=0;shift-=8)data.push((n>>>shift)&255);
  const R=(a,n)=>(a>>>n)|(a<<(32-n));
  for(let o=0;o<data.length;o+=64){
    const w=Array(64);
    for(let j=0;j<16;j++)w[j]=(data[o+j*4]<<24)|(data[o+j*4+1]<<16)|(data[o+j*4+2]<<8)|data[o+j*4+3];
    for(let j=16;j<64;j++){
      const a=w[j-15],b=w[j-2];
      w[j]=(w[j-16]+(R(a,7)^R(a,18)^(a>>>3))+w[j-7]+(R(b,17)^R(b,19)^(b>>>10)))|0;
    }
    let [a,b,c,d,e,f,g,h]=H;
    for(let j=0;j<64;j++){
      const t1=(h+(R(e,6)^R(e,11)^R(e,25))+((e&f)^(~e&g))+K[j]+w[j])|0;
      const t2=((R(a,2)^R(a,13)^R(a,22))+((a&b)^(a&c)^(b&c)))|0;
      h=g;g=f;f=e;e=(d+t1)|0;d=c;c=b;b=a;a=(t1+t2)|0;
    }
    for(const[j,n]of [a,b,c,d,e,f,g,h].entries())H[j]=(H[j]+n)|0;
  }
  return H.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");
}
function w51Decode64(s) {
  const alphabet="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
  if(!/^(?:[A-Za-z0-9+/]{4})*(?:[A-Za-z0-9+/]{2}==|[A-Za-z0-9+/]{3}=)?$/.test(s))throw Error("Invalid base64");
  let acc=0,bits=0;const bytes=[];
  for(const c of s){if(c==="=")break;acc=(acc<<6)|alphabet.indexOf(c);bits+=6;if(bits>=8){bits-=8;bytes.push((acc>>>bits)&255);}}
  if(bits && (acc&((1<<bits)-1)))throw Error("Noncanonical base64 padding");
  return bytes;
}
function decodeW51SuccessorLog(log) {
  let frame=null,ended=false;
  for(const line of log.split(/\r?\n/)){
    let m=line.match(/W51_SUCCESSOR_BEGIN ([0-9a-f]{64}) ([0-9]+) ([0-9]+)\s*$/);
    if(m){if(frame)throw Error("Multiple proposal frames");frame={sha256:m[1],length:Number(m[2]),count:Number(m[3]),parts:[]};if(frame.length>4194304||frame.count<1||frame.count>3000)throw Error("Frame size");continue;}
    m=line.match(/W51_SUCCESSOR_CHUNK ([0-9]+) ([A-Za-z0-9+/=]+)\s*$/);
    if(m){if(!frame||ended||Number(m[1])!==frame.parts.length+1)throw Error("Chunk order");frame.parts.push(w51Decode64(m[2]));continue;}
    m=line.match(/W51_SUCCESSOR_END ([0-9a-f]{64})\s*$/);
    if(m){if(!frame||ended||m[1]!==frame.sha256)throw Error("End mismatch");ended=true;}
  }
  if(!frame||!ended||frame.parts.length!==frame.count)throw Error("Incomplete proposal");
  const bytes=frame.parts.flat();
  if(bytes.length!==frame.length||w51Sha256(bytes)!==frame.sha256)throw Error("Proposal checksum mismatch");
  if(bytes.some(x=>x>127))throw Error("Pinned planner JSON must be ASCII escaped");
  let raw="";for(let i=0;i<bytes.length;i+=4096)raw+=String.fromCharCode(...bytes.slice(i,i+4096));
  return {sha256:frame.sha256,bytes:bytes.length,raw,proposal:JSON.parse(raw)};
}
if(typeof module!=="undefined")module.exports={w51Sha256,w51Decode64,decodeW51SuccessorLog};

