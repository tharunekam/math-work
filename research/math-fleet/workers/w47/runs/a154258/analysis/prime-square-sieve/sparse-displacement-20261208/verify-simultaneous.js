'use strict';
// Independent SPF sieve and exact arithmetic; compares every decimal modulus to the Python SHA256.
const expected=[[16,11,6,18,15,5,6,18,"d3d102e722c3b3149957ea081dbc3d78eef097f90ecc304c7f0d8d2b28df51d4"],[32,18,10,26,31,10,12,34,"b729af700c54faa856770a9a7b3b7603e772ebfe6e6fc2f13fc864a60f4f4067"],[64,26,14,37,64,17,24,70,"c9216bbd77ef96ac7d908a823b7b11161b9ffcf2f8ddbdea8c50b875cdcc70f6"],[128,37,18,52,119,30,49,146,"c3813a5bbbe9388c57d5e32315e62e2b5a822d1bbaeb471ea3302c4c3c1d21c4"],[256,52,26,69,237,53,104,310,"fa93bf1fad38e01084024d5c56a1ba1cc15efdd81e18b02eac0d73aecae89c2d"],[512,69,36,82,458,94,208,622,"da2678c1d95dcb20b0387ee38c330f873b8c2e2267bf3b917778dd29dc898d5e"],[1024,82,43,101,784,157,388,1163,"cb9b9314880c785ce3d5434f95c22a0927780eab45eacb05d838b458104cb982"],[2048,101,50,122,1348,260,712,2136,"ca02958a9adf2f7d88206a55bfacbbd1d026630aaa6fc55cedd279b0a868f6fd"],[4096,122,60,151,2250,439,1331,3993,"1b42e08fa46fc2b61ccecbf4497c9e1d218034b4b162b8d7223556d5160fd880"],[8192,151,78,165,3854,705,2335,7003,"f17dd92f61980316fdec26807840fa140406579e737855447e8b2267981e0539"],[16384,165,84,197,5057,911,3166,9496,"42283ec5179738f8e32b439659bdabbe553e7230ed579a706bdcb266ab9a9892"],[32768,197,97,226,7807,1367,5144,15430,"4faf85a04dc98937654b4167b668ea64e640b0366a3047d1060c3c1a2b7180d1"],[65536,226,111,249,11127,1867,7487,22460,"cc944decab4dc8dfaaba53bd55820a7b97d70edd93a57aa1c95bd064149a4586"],[131072,249,126,283,14539,2386,10067,30199,"95bc595828f636bbebe58ec10b586d6066167a35b707741b13372cb704e0a6de"],[262144,283,143,324,19568,3087,13708,41123,"e1f3fc75b5f384666d15a1d5dd3eddeeaeab1283576d2fd5a50b48298832a6bf"],[524288,324,160,360,26918,4047,19054,57162,"4f21efe1d8fb980ca415d2c8634cae5c189fa2b1272f809eacd6a690bab6df74"],[1000000,358,176,379,34402,4984,24580,73739,"a0599cdbbdf46a25458761650ff9f0f12c04808c448ff6229e3b91245986dd24"]];
function sha256Ascii(s) {
 const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];
 const H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];
 const n=Math.ceil((s.length+9)/64)*64, a=new Uint8Array(n);for(let i=0;i<s.length;i++)a[i]=s.charCodeAt(i);a[s.length]=128;let len=BigInt(s.length)*8n;for(let i=0;i<8;i++){a[n-1-i]=Number(len&255n);len>>=8n}
 const rotr=(x,k)=>(x>>>k)|(x<<(32-k));const w=new Uint32Array(64);
 for(let pos=0;pos<n;pos+=64){for(let i=0;i<16;i++){let j=pos+4*i;w[i]=(a[j]<<24)|(a[j+1]<<16)|(a[j+2]<<8)|a[j+3]}
 for(let i=16;i<64;i++){let x=w[i-15],y=w[i-2];w[i]=(w[i-16]+(rotr(x,7)^rotr(x,18)^(x>>>3))+w[i-7]+(rotr(y,17)^rotr(y,19)^(y>>>10)))>>>0}
 let [A,B,C,D,E,F,G,I]=H;
 for(let i=0;i<64;i++){let t1=(I+(rotr(E,6)^rotr(E,11)^rotr(E,25))+((E&F)^((~E)&G))+K[i]+w[i])>>>0;let t2=((rotr(A,2)^rotr(A,13)^rotr(A,22))+((A&B)^(A&C)^(B&C)))>>>0;[I,G,F,E,D,C,B,A]=[G,F,E,(D+t1)>>>0,C,B,A,(t1+t2)>>>0]}
 [A,B,C,D,E,F,G,I].forEach((x,i)=>H[i]=(H[i]+x)>>>0);}
 return H.map(x=>x.toString(16).padStart(8,"0")).join("")
}
function replay(expected,sha256Ascii) {
 const assert=(x,msg)=>{if(!x)throw Error(msg)};
 assert(sha256Ascii("abc")==="ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad","SHA test");
 const gcd=(a,b)=>{while(b){[a,b]=[b,a%b]}return a};
 const N=1000001,sp=new Uint32Array(N+1);
 for(let p=2;p<=N;p++)if(!sp[p]){sp[p]=p;if(p*p<=N)for(let x=p*p;x<=N;x+=p)if(!sp[x])sp[x]=p;}
 let fib=[0,1];while(fib.at(-1)<=2000000)fib.push(fib.at(-1)+fib.at(-2));
 function shifts(X){let v=[];for(let j=2;j<fib.length&&fib[j]*fib[j]+1<=X;j++)for(let i=2;i<fib.length&&fib[i]+fib[j]*fib[j]<=X;i++)if(i%3!==0||j%3!==0)v.push(fib[i]+fib[j]*fib[j]);v.sort((x,y)=>x-y);return v.filter((x,i)=>!i||v[i-1]!==x)}
 let rows=[];
 for(let e of expected){
  let B=e[0],T=shifts(B),U=shifts(2*B);
  let seen=new Uint8Array(2*B+1);
  for(let t of T)for(let h of U){let d=h-t;if(Math.abs(d)<=B&&d%2===0)seen[d+B]=1;}
  let qset=new Set(),count=0;
  for(let d=-B;d<=B;d++)if(seen[d+B]){count++;if(d!==0&&d!==2){let v=Math.abs(d-1),q=sp[v];assert(q>=3&&v%q===0,"factor");qset.add(q)}}
  let P=1n;for(let q of qset)P*=BigInt(q);
  let z=2n*BigInt(B+1);P=P/gcd(P,z)*z;
  let A=P-1n,E=A*A-2n,Q=P*E,b=Q-A;
  assert(P%2n===0n&&b>BigInt(B)+E&&b<Q&&gcd(b,Q)===1n&&b%P===1n&&(b+A)%E===0n&&b*b-BigInt(B)>E&&b*b-BigInt(B)>b,"bounds");
  for(let q of qset)assert(P%BigInt(q)===0n&&b%BigInt(q)===1n,"divisor period");
  let qstr=String(Q),pstr=String(P);
  let row=[B,T.length,T.filter(t=>t%2===0).length,U.length,count,qset.size,pstr.length,qstr.length,sha256Ascii(qstr)];
  assert(JSON.stringify(row)===JSON.stringify(e),"cross-check row "+B);
  rows.push({summary:row,Q:qstr,P:pstr,b:String(b),factors:[...qset].sort((x,y)=>x-y)});
 }
 assert(rows.reduce((n,r)=>n+r.summary[4],0)===128578,"count");
 return rows;
}
console.log(JSON.stringify(replay(expected,sha256Ascii).map(r=>r.summary)));
