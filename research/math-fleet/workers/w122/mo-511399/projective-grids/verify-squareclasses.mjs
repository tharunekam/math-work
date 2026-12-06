import {readFileSync} from 'node:fs';
import {isDeepStrictEqual} from 'node:util';
import {fac} from './retained-mark-completions.mjs';
import {root} from './two-marked-family.mjs';
const abs=x=>x<0n?-x:x;
function getSupport(abc){const candidates=abc.map((a,i)=>{const b=abc[(i+1)%3],c=abc[(i+2)%3],same=[...new Set([...fac(abs(a-b)),...fac(abs(a-c))])].filter(p=>a%p);return {anchor:i,primes:same.map(String),number:2**same.length}});return candidates.sort((r,s)=>r.number-s.number)[0];}

function boundedSquareClasses(model,limit,selection=null) {
 const abc=model.abc.map(BigInt);
 const known=[...new Set([...model.known,...model.extra.map(pair=>pair[0])])].map(BigInt);
 const pList=[64];for(let p=3;p<=233;p+=2){
   let prime=true;for(let q=3;q*q<=p;q+=2)if(p%q===0){prime=false;break}
   if(prime)pList.push(p);
 }
 const mod=(x,p)=>(x%p+p)%p;
 const squares=pList.map(p=>{
   const row=new Uint8Array(p);for(let z=0;z<p;z++)row[z*z%p]=1;return row;
 });
 const extras=new Map(),classes=[],kernels=new Map();
 for(let i=0;i<3;i++){
   if(selection&&selection.anchor!==i)continue;
   const a=abc[i],b=abc[(i+1)%3],c=abc[(i+2)%3],ds=new Map();
   for(const x of known){
     const value=1n+a*x,key=String(value);
     if(!kernels.has(key)){
       const factorization=fac(value),d=factorization.reduce((v,p)=>v%p===0n?v/p:v*p,1n);
       const s=root(value/d);if(d*s*s!==value)throw Error('Square class factorization');
       kernels.set(key,[d,s]);
     }
     const [d,s]=kernels.get(key);
     if(!ds.has(String(d)))ds.set(String(d),[]);
     ds.get(String(d)).push([s,x]);
   }
   if(selection){
     let divisors=[1n];
     for(const prime of selection.primes.map(BigInt))divisors=divisors.concat(divisors.map(d=>d*prime));
     for(const divisor of divisors)if(!ds.has(String(divisor)))ds.set(String(divisor),[]);
     if(ds.size!==divisors.length)throw Error('Known square class outside difference support');
   }
   for(const [label,controls] of ds){
     const d=BigInt(label),masks=pList.map((p,j)=>{
       const P=BigInt(p),A=Number(a%P),B=Number(b%P),C=Number(c%P),D=Number(d%P),allowed=new Uint8Array(p);
       let count=0;
       for(let s=0;s<p;s++){
         const v=(D*(s*s%p)+p-1)%p;
         const n=D*((A+B*v)%p)%p*((A+C*v)%p)%p;
         allowed[s]=squares[j][n];count+=allowed[s];
       }
       for(const [s] of controls)if(!allowed[Number(s%P)])throw Error('Modular square-class control');
       const words=new Uint32Array(p);
       let bits=0;for(let j=0;j<32;j++)bits|=allowed[j%p]<<j;
       for(let start=0;start<p;start++){words[start]=bits;bits=(bits>>>1)|(allowed[(start+32)%p]<<31)}
       return{p,allowed,count,words};
     }).sort((v,w)=>v.count*w.p-w.count*v.p);
     let survivors=0,integral=0,exact=0;
     const seen=new Set();
     for(let first=1;first<=limit;first+=32){
       let bits=-1;
       for(const row of masks){bits&=row.words[first%row.p];if(!bits)break}
       while(bits){
       const bit=bits&-bits,j=first+31-Math.clz32(bit);
       bits^=bit;if(j>limit)continue;
       survivors++;const s=BigInt(j),numerator=d*s*s-1n;
       if(numerator<=0n||numerator%a)continue;
       integral++;const x=numerator/a,n=abc.reduce((v,t)=>v*(1n+t*x),1n),y=root(n);
       if(y*y!==n)continue;
       exact++;seen.add(String(x));
       if(!known.includes(x))extras.set(String(x),[String(x),String(y)]);
     }
     }
     for(const [s,x] of controls)if(s<=BigInt(limit)&&!seen.has(String(x)))throw Error('Exact square-class control');
     classes.push({anchor:i,squarefree:label,controls:controls.map(z=>z.map(String)),survivors,integral,exact});
   }
 }
 return {abc:model.abc,limit,classes,extra:[...extras.values()].sort((r,s)=>BigInt(r[0])<BigInt(s[0])?-1:1)};
}

const read=name=>JSON.parse(readFileSync(new URL(name,import.meta.url),'utf8'));
const freeModels=read('free-chebyshev-receipt.json').rectangles[1].results.flatMap(row=>row.models);
const oddModels=read('odd-chebyshev-rectangle.json').rows.flatMap(row=>row.models);
const models=new Map([...oddModels,...freeModels].map(model=>[model.abc.join(','),model]));
const retained=read('free-b-retained-squareclasses.json'),extended=read('extended-squareclass-search.json');
for(const expected of retained.results){
  const model=models.get(expected.abc.join(','));
  const result=boundedSquareClasses(model,retained.squarepartLimit);
  if(!isDeepStrictEqual(result,expected))throw Error('Retained square classes changed for '+model.abc);
}
for(const expected of extended.rows){
  const model=models.get(expected.abc.join(','));
  const selectedSupport=getSupport(model.abc.map(BigInt));
  if(selectedSupport.anchor!==expected.selectedSupport.anchor||
    !isDeepStrictEqual([...selectedSupport.primes].sort(),[...expected.selectedSupport.primes].sort()))
    throw Error('Prime support changed for '+model.abc);
  const result=boundedSquareClasses(model,extended.squarePartLimit,expected.selectedSupport);
  if(!isDeepStrictEqual({selectedSupport:expected.selectedSupport,...result},expected))
    throw Error('Full square classes changed for '+model.abc);
}
console.log(JSON.stringify({retainedModels:retained.results.length,retainedClasses:retained.classes,
  extendedModels:extended.rows.length,extendedClasses:extended.classCount}));
