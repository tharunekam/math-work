import { readFileSync } from 'node:fs';
const data=JSON.parse(readFileSync(new URL('./dujella-individual-sources.json',import.meta.url)));function isqrt(n) {
  if (n < 0n) throw Error("negative radicand");
  if (n < 2n) return n;
  let y = 1n << BigInt((n.toString(2).length + 1) >> 1);
  for (;;) {
    const z = (y + n / y) >> 1n;
    if (z >= y) return y;
    y = z;
  }
}
function square(n) { const q = isqrt(n); return q*q === n; }
function gcd(a,b) { while (b) [a,b]=[b,a%b]; return a<0n ? -a : a; }


function abscissas(row){
 const trailing=row.match(/\[([^\]]+)\]$/);if(!trailing)throw Error('row format');
 return trailing[1].split(',').map(BigInt);
}
const plus=abscissas(data.data[1][0]),minus=abscissas(data.data[1][1]);
const sols=[],actual=[];
for(const [sign,zs] of [[1n,plus],[-1n,minus]])for(const z of zs){
 const f=z**3n+z*z+(sign>0n?-49n:-113n)*z+(sign>0n?95n:111n);
 if(f<0n||!square(f))throw Error('table point off curve');
 const X=z-(sign>0n?5n:1n);if(X<0n||X%2n||!square(X/2n))continue;
 const t=X/2n,dd=sign>0n?2n:4n;if((t+7n)%dd)continue;const q=(t+7n)/dd,S=2n*q-3n;
 const D2=2n*q*q-6n*q+1n;if((t-1n)%8n||!square(D2))continue;
 const x=(t-1n)/8n;if(x<0n)continue;const D=isqrt(D2),C=S*S-8n,product=(1n+x)*(1n+8n*x)*(1n+C*x);
 if(!square(product))throw Error('original cubic');sols.push({sign:Number(sign),q:Number(q),S:Number(S),absD:Number(D),abscissa:Number(z),root:Number(isqrt(t)),x:Number(x),C:Number(C)});
}
for(const dir of [-1,1]){
 let S=3n,D=-1n,j=-1,previous=0n;
 while(S<=5333n){
   for(const s of sols)if(S===BigInt(s.S))actual.push({...s,j,D:Number(D)});
   const ns=3n*S+BigInt(dir)*4n*D,nd=BigInt(dir)*2n*S+3n*D;
   if(dir===-1&&ns<=S||dir===1&&ns<=S||previous>S)throw Error('orbit direction');
   previous=S;S=ns;D=nd;j+=dir;
 }
}
const independ=[...new Set(data.data[3].integral.map(x=>x.slice(1,x.indexOf(','))))].sort((a,b)=>Number(a)-Number(b));
if(independ.join()!==plus.join()||actual.length!==5||actual.filter(t=>t.x>3).length!==1||!actual.some(t=>t.x===666&&t.j===4))throw Error('all-index result');
console.log(JSON.stringify({publishedAbscissaCounts:[plus.length,minus.length],solutions:actual},null,2));
