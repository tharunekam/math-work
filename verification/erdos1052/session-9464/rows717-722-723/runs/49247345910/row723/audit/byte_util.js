
function utf8encode(s){const a=[];for(const ch of s){const c=ch.codePointAt(0);if(c<=127)a.push(c);else if(c<=2047)a.push(192|(c>>6),128|(c&63));else if(c<=65535)a.push(224|(c>>12),128|((c>>6)&63),128|(c&63));else a.push(240|(c>>18),128|((c>>12)&63),128|((c>>6)&63),128|(c&63));}return new Uint8Array(a);}
function sha256(a){
 const k=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];
 const h=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];
 const b=new Uint8Array(Math.ceil((a.length+9)/64)*64);b.set(a);b[a.length]=128;
 const hi=Math.floor(a.length/0x20000000),lo=(a.length*8)>>>0;
 for(let i=0;i<4;i++){b[b.length-8+i]=(hi>>>(24-8*i))&255;b[b.length-4+i]=(lo>>>(24-8*i))&255;}
 const w=new Int32Array(64);const R=(x,n)=>(x>>>n)|(x<<(32-n));
 for(let offset=0;offset<b.length;offset+=64){
  for(let i=0;i<16;i++){const j=offset+4*i;w[i]=(b[j]<<24)|(b[j+1]<<16)|(b[j+2]<<8)|b[j+3];}
  for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2];w[i]=(w[i-16]+(R(x,7)^R(x,18)^(x>>>3))+w[i-7]+(R(y,17)^R(y,19)^(y>>>10)))|0;}
  let [a0,b0,c0,d0,e0,f0,g0,h0]=h;
  for(let i=0;i<64;i++){const t1=(h0+(R(e0,6)^R(e0,11)^R(e0,25))+((e0&f0)^(~e0&g0))+k[i]+w[i])|0;const t2=((R(a0,2)^R(a0,13)^R(a0,22))+((a0&b0)^(a0&c0)^(b0&c0)))|0;h0=g0;g0=f0;f0=e0;e0=(d0+t1)|0;d0=c0;c0=b0;b0=a0;a0=(t1+t2)|0;}
  const v=[a0,b0,c0,d0,e0,f0,g0,h0];for(let i=0;i<8;i++)h[i]=(h[i]+v[i])|0;
 }
 return h.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");
}
function b64decode(s){if(s.length%4||!/^(?:[A-Za-z0-9+/]{4})*(?:[A-Za-z0-9+/]{2}==|[A-Za-z0-9+/]{3}=)?$/.test(s))throw Error("Invalid base64");const chars="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/",a=[];for(let i=0;i<s.length;i+=4){const n=(chars.indexOf(s[i])<<18)|(chars.indexOf(s[i+1])<<12)|((s[i+2]==="="?0:chars.indexOf(s[i+2]))<<6)|(s[i+3]==="="?0:chars.indexOf(s[i+3]));a.push((n>>>16)&255);if(s[i+2]!=="=")a.push((n>>>8)&255);if(s[i+3]!=="=")a.push(n&255);}return new Uint8Array(a);}
function utf8decode(a){let s="";for(let i=0;i<a.length;){const x=a[i++];let c,n,min;if(x<=127){c=x;n=0;min=0;}else if(x>=194&&x<=223){c=x&31;n=1;min=128;}else if(x>=224&&x<=239){c=x&15;n=2;min=2048;}else if(x>=240&&x<=244){c=x&7;n=3;min=65536;}else throw Error("Invalid UTF8 lead");if(i+n>a.length)throw Error("Truncated UTF8");while(n--){const v=a[i++];if((v&192)!==128)throw Error("Invalid UTF8 continuation");c=(c<<6)|(v&63);}if(c<min||c>0x10ffff||(c>=0xd800&&c<=0xdfff))throw Error("Invalid UTF8 point");s+=String.fromCodePoint(c);}return s;}

function sha1(a) {
 const h=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0],b=new Uint8Array(Math.ceil((a.length+9)/64)*64);
 b.set(a);b[a.length]=128;const hi=Math.floor(a.length/0x20000000),lo=(a.length*8)>>>0;
 for(let i=0;i<4;i++){b[b.length-8+i]=(hi>>>(24-8*i))&255;b[b.length-4+i]=(lo>>>(24-8*i))&255;}
 const w=new Int32Array(80),L=(x,n)=>(x<<n)|(x>>>(32-n));
 for(let p=0;p<b.length;p+=64){for(let i=0;i<16;i++){const j=p+4*i;w[i]=(b[j]<<24)|(b[j+1]<<16)|(b[j+2]<<8)|b[j+3];}for(let i=16;i<80;i++)w[i]=L(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);
 let [a0,b0,c0,d0,e0]=h;
 for(let i=0;i<80;i++){let f,k;if(i<20){f=(b0&c0)|(~b0&d0);k=0x5a827999;}else if(i<40){f=b0^c0^d0;k=0x6ed9eba1;}else if(i<60){f=(b0&c0)|(b0&d0)|(c0&d0);k=0x8f1bbcdc;}else{f=b0^c0^d0;k=0xca62c1d6;}const t=(L(a0,5)+f+e0+k+w[i])|0;e0=d0;d0=c0;c0=L(b0,30);b0=a0;a0=t;}
 const v=[a0,b0,c0,d0,e0];for(let i=0;i<5;i++)h[i]=(h[i]+v[i])|0;}
 return h.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");
}
function gitblob(a){const hdr=utf8encode("blob "+a.length+"\0"),b=new Uint8Array(hdr.length+a.length);b.set(hdr);b.set(a,hdr.length);return sha1(b);}
