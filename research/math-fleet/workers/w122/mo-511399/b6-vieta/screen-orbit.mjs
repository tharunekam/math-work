import {readFileSync} from 'node:fs';
import {integerSquareRoot} from '../common-pell-triples/verify.mjs';

function screenPolynomial(poly,parameter,limit){
 const mods=[64];for(let p=3;p<=233;p+=2){let ok=true;for(let d=3;d*d<=p;d+=2)if(p%d===0){ok=false;break;}if(ok)mods.push(p);}
 const rows=mods.map(p=>{const P=BigInt(p),qs=poly.map(s=>Number((BigInt(s)%P+P)%P)),sq=new Uint8Array(p),allowed=new Uint8Array(p);for(let y=0;y<p;y++)sq[y*y%p]=1;
   let count=0;for(let k=0;k<p;k++){const b=parameter(k,p),q=(4*b+1)%p;let x=0;for(let i=qs.length-1;i>=0;i--)x=(x*q+qs[i])%p;allowed[k]=sq[(8*x+1)%p];count+=allowed[k];}
   const words=new Uint32Array(p);let bits=0;for(let j=0;j<32;j++)bits|=allowed[j%p]<<j;for(let j=0;j<p;j++){words[j]=bits;bits=(bits>>>1)|(allowed[(j+32)%p]<<31);}
   return {p,count,words};
 }).sort((a,b)=>a.count*b.p-b.count*a.p);
 const found=[];let survivors=0;
 for(let first=1;first<=limit;first+=32){let bits=-1;for(const row of rows){bits&=row.words[first%row.p];if(!bits)break;}
 for(;bits;){const bit=bits&-bits,k=first+31-Math.clz32(bit);bits^=bit;if(k>limit)continue;survivors++;
 const b=parameter(BigInt(k),null),q=4n*b+1n,x=poly.reduceRight((t,v)=>t*q+BigInt(v),0n),z=8n*x+1n,y=integerSquareRoot(z);
 if(y*y===z)found.push({k,b:String(b),x:String(x),root:String(y)});
 }}
 return {survivors,found};
}

const points=JSON.parse(readFileSync(new URL('orbit-polynomials.json',import.meta.url),'utf8')).points;
const direct=v=>v,plus=(k,p)=>p===null?3n*k*(16n*k+3n):3*k*(16*k+3)%p;
const minus=(k,p)=>p===null?3n*k*(16n*k-3n):(3*k*(16*k-3)%p+p)%p;
const ordinary=points.filter(m=>m.xInQ.length>1).map(m=>{const p=m.xInQ;return {
  degree:p.length-1,raw:screenPolynomial(p,direct,10000000),
  plus:p.length>2?screenPolynomial(p,plus,100000):null,minus:p.length>2?screenPolynomial(p,minus,100000):null};});
const pell=[];let y=15n,z=10n;
for(let j=1;j<=100;j++){
  [y,z]=[665857n*y+941664n*z,470832n*y+665857n*z];const b=(z-10n)/48n,q=4n*b+1n,extras=[];
  for(const poly of points.filter(m=>m.xInQ.length>1)){const x=poly.xInQ.reduceRight((t,v)=>t*q+BigInt(v),0n);
    if(integerSquareRoot(8n*x+1n)**2n===8n*x+1n)extras.push(poly.xInQ.length-1);}
  if(y*y-2n*z*z!==25n||!extras.includes(2))throw Error('Pell iterate');
  pell.push({j,digits:String(b).length,extras});
}
console.log(JSON.stringify({ordinary,pell}));
