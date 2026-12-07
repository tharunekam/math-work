function digest(message, algorithm="sha256") {
 const binary = unescape(encodeURIComponent(message)), a = Array.from(binary,c=>c.charCodeAt(0)), bits=a.length*8;
 a.push(128);while(a.length%64!==56)a.push(0);for(let i=7;i>=0;i--)a.push(Math.floor(bits/2**(8*i))%256);
 const words=[];for(let i=0;i<a.length;i+=4)words.push(a[i]<<24|a[i+1]<<16|a[i+2]<<8|a[i+3]);
 const hex=w=>(w>>>0).toString(16).padStart(8,"0");
 if(algorithm==="sha1"){let H=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0],rot=(x,b)=>x<<b|x>>>(32-b);for(let o=0;o<words.length;o+=16){let w=words.slice(o,o+16);for(let i=16;i<80;i++)w[i]=rot(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);let [a,b,c,d,e]=H;for(let i=0;i<80;i++){const f=i<20?(b&c)|(~b&d):i<40?b^c^d:i<60?(b&c)|(b&d)|(c&d):b^c^d;const k=i<20?0x5a827999:i<40?0x6ed9eba1:i<60?0x8f1bbcdc:0xca62c1d6;const next=rot(a,5)+f+e+k+w[i]|0;e=d;d=c;c=rot(b,30);b=a;a=next;}H=H.map((v,i)=>(v+[a,b,c,d,e][i])|0);}return H.map(hex).join("");}
 if(algorithm!=="sha256")throw Error("unsupported digest");const primes=[];for(let n=2;primes.length<64;n++)if(!primes.some(p=>n%p===0))primes.push(n);
 const K=primes.map(n=>Math.floor(Math.cbrt(n)*2**32)>>>0);let H=primes.slice(0,8).map(n=>Math.floor(Math.sqrt(n)*2**32)>>>0);const r=(x,n)=>x>>>n|x<<(32-n);
 for(let o=0;o<words.length;o+=16){let w=words.slice(o,o+16);for(let i=16;i<64;i++){let x=w[i-15],y=w[i-2];w[i]=(w[i-16]+(r(x,7)^r(x,18)^(x>>>3))+w[i-7]+(r(y,17)^r(y,19)^(y>>>10)))|0;}let [a,b,c,d,e,f,g,h]=H;for(let i=0;i<64;i++){let t1=(h+(r(e,6)^r(e,11)^r(e,25))+((e&f)^(~e&g))+K[i]+w[i])|0,t2=((r(a,2)^r(a,13)^r(a,22))+((a&b)^(a&c)^(b&c)))|0;h=g;g=f;f=e;e=(d+t1)|0;d=c;c=b;b=a;a=(t1+t2)|0;}H=H.map((v,i)=>(v+[a,b,c,d,e,f,g,h][i])|0);}return H.map(hex).join("");
}
