// Standalone dependency-free U8-array helpers for finite W102 certificates.
export function sha256(bytes){
 const rotr=(x,n)=>(x>>>n)|(x<<(32-n));const primes=[];
 for(let n=2;primes.length<64;n++){if(primes.every(p=>p*p>n||n%p!==0))primes.push(n);}
 const K=primes.map(p=>Math.floor((Math.cbrt(p)%1)*4294967296)),H=primes.slice(0,8).map(p=>Math.floor((Math.sqrt(p)%1)*4294967296));
 const b=new Uint8Array(64*Math.ceil((bytes.length+9)/64));b.set(bytes);b[bytes.length]=128;
 const dv=new DataView(b.buffer);dv.setUint32(b.length-8,Math.floor(bytes.length/536870912));dv.setUint32(b.length-4,bytes.length*8);
 let W=new Uint32Array(64);for(let j=0;j<b.length;j+=64){for(let t=0;t<16;t++)W[t]=dv.getUint32(j+4*t);for(let t=16;t<64;t++){let x=W[t-15],y=W[t-2];W[t]=W[t-16]+(rotr(x,7)^rotr(x,18)^(x>>>3))+W[t-7]+(rotr(y,17)^rotr(y,19)^(y>>>10));}
 let [a,z,c,d,e,f,g,h]=H;for(let t=0;t<64;t++){const w=h+(rotr(e,6)^rotr(e,11)^rotr(e,25))+((e&f)^(~e&g))+K[t]+W[t],v=(rotr(a,2)^rotr(a,13)^rotr(a,22))+((a&z)^(a&c)^(z&c));h=g;g=f;f=e;e=(d+w)|0;d=c;c=z;z=a;a=(w+v)|0;}const U=[a,z,c,d,e,f,g,h];for(let i=0;i<8;i++)H[i]=(H[i]+U[i])>>>0;}
 return H.map(v=>v.toString(16).padStart(8,'0')).join('');
}

export function inflateZlib(input,expected){
 const bytes=typeof input==='string'?Uint8Array.fromBase64(input):input;
 if(bytes.length<6||(bytes[0]&15)!==8||(bytes[0]>>4)>7||(((bytes[0]<<8)+bytes[1])%31)!==0||(bytes[1]&32))throw Error('invalid zlib header');
 const out=new Uint8Array(expected);let pos=2,bits=0,nb=0,wp=0;
 const take=n=>{while(nb<n){if(pos>=bytes.length-4)throw Error('truncated deflate block');bits|=bytes[pos++]<<nb;nb+=8;}let value=bits&((1<<n)-1);bits>>>=n;nb-=n;return value;};
 const tree=lens=>{let counts=new Uint16Array(16),next=new Uint32Array(16),map=new Map;for(let n of lens){if(n>15)throw Error('bad code length');if(n)counts[n]++;}let k=0;for(let n=1;n<=15;n++){k=(k+counts[n-1])*2;next[n]=k;if(k+counts[n]>2**n)throw Error('oversubscribed code table');}for(let i=0;i<lens.length;i++){let n=lens[i];if(n)map.set((1<<n)+next[n]++,i);}return map;};
 const sym=tree=>{let c=1;for(let n=1;n<=15;n++){c=2*c+take(1);let v=tree.get(c);if(v!==undefined)return v;}throw Error('invalid Huffman code');};
 const lit=(x)=>{if(wp>=out.length)throw Error('inflated length exceeds bound');out[wp++]=x;};
 const ord=[16,17,18,0,8,7,9,6,10,5,11,4,12,3,13,2,14,1,15],LB=[3,4,5,6,7,8,9,10,11,13,15,17,19,23,27,31,35,43,51,59,67,83,99,115,131,163,195,227,258],LE=[0,0,0,0,0,0,0,0,1,1,1,1,2,2,2,2,3,3,3,3,4,4,4,4,5,5,5,5,0];
 let last;do{last=take(1);let typ=take(2),L,D;if(!typ){take(nb%8);let n=take(16),nn=take(16);if((n^nn)!==65535)throw Error('stored block complement');while(n--)lit(take(8));continue;}
 if(typ===1){L=tree(Array.from({length:288},(_,i)=>i<144?8:i<256?9:i<280?7:8));D=tree(Array(32).fill(5));}
 else if(typ===2){let nl=257+take(5),nd=1+take(5),nc=4+take(4),cl=Array(19).fill(0);if(nl>286)throw Error('invalid lit alphabet');for(let i=0;i<nc;i++)cl[ord[i]]=take(3);const C=tree(cl),lens=[];while(lens.length<nl+nd){let s=sym(C);if(s<16)lens.push(s);else{if(s===16&&!lens.length)throw Error('missing preceding code');let v=s===16?lens[lens.length-1]:0,n=s===16?3+take(2):s===17?3+take(3):11+take(7);for(let j=0;j<n;j++)lens.push(v);}}if(lens.length!==nl+nd||!lens[256])throw Error('invalid lengths');L=tree(lens.slice(0,nl));D=tree(lens.slice(nl));}
 else throw Error('reserved block type');
 for(;;){let c=sym(L);if(c<256){lit(c);continue;}if(c===256)break;if(c>285)throw Error('reserved length');let n=LB[c-257]+take(LE[c-257]),d=sym(D);if(d>29)throw Error('reserved distance');let x=d<4?0:(d>>1)-1,dist=d<4?d+1:1+((2+(d&1))<<x)+take(x);if(dist>wp)throw Error('invalid backward distance');while(n--)lit(out[wp-dist]);}
 }while(!last);
 if(wp!==expected||pos!==bytes.length-4)throw Error('wrong length or unexpected trailing data');let a=1,z=0;for(let x of out){a=(a+x)%65521;z=(z+a)%65521;}const check=new DataView(bytes.buffer,bytes.byteOffset+bytes.length-4,4).getUint32(0);if(((z*65536+a)>>>0)!==check)throw Error('Adler32 mismatch');return out;
}
