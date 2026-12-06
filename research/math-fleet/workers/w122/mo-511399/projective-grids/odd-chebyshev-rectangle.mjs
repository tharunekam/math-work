import {readFileSync} from 'node:fs';
import {isDeepStrictEqual} from 'node:util';
import {root} from './two-marked-family.mjs';
import {genericCover} from '../sadowski-special-fibers/verify_generic_norm_cover.mjs';

function oddChebyshevSearch(Bnum,degree,kLimit,inputLimit) {
 if(![Bnum,degree,kLimit,inputLimit].every(Number.isSafeInteger)||Bnum<3||degree<3||degree%2===0||kLimit<1||inputLimit<1)throw Error('Invalid odd family search bounds');
 const B=BigInt(Bnum),gcd=(x,y)=>{while(y)[x,y]=[y,x%y];return x};
 const L=(B-2n)*(B+2n)/gcd(B-2n,B+2n);
 let previous=[2n],polynomial=[B,L];
 for(let n=2;n<=degree;n++){
   const next=Array(polynomial.length+1).fill(0n);
   for(let i=0;i<polynomial.length;i++){next[i]+=B*polynomial[i];next[i+1]+=L*polynomial[i]}
   for(let i=0;i<previous.length;i++)next[i]-=previous[i];
   previous=polynomial;polynomial=next;
 }
 polynomial[0]-=B;
 if(polynomial.some(c=>c%L))throw Error('Integral coefficient polynomial');
 const coefficients=polynomial.map(c=>c/L),a0=coefficients[0],groups=new Map();
 const horner=(coeff,x,modulus)=>{
   let value=0n;
   for(let i=coeff.length-1;i>=0;i--){value=value*x+coeff[i];if(modulus)value%=modulus}
   return value;
 };
 const regularPolynomial=coefficients.slice(1);regularPolynomial[0]-=1n;
 let validParameters=0,regularIntegral=0;
 for(let index=1;index<=kLimit;index++){
   const k=BigInt(index);if(k===a0)continue;
   validParameters++;
   const g=gcd(a0,k),a=a0/g;
   if(horner(regularPolynomial,k,a))continue;
   regularIntegral++;
   const scale=Number(g);
   if(!groups.has(scale))groups.set(scale,[]);
   groups.get(scale).push(index/scale);
 }
 const primes=[64];
 for(let p=3;p<=127;p+=2){
   let prime=true;for(let f=3;f*f<=p;f+=2)if(p%f===0){prime=false;break}
   if(prime)primes.push(p);
 }
 const squareTables=primes.map(p=>{const squares=new Uint8Array(p);for(let i=0;i<p;i++)squares[i*i%p]=1;return {p,squares}});
 let inputTrials=0,modularSurvivors=0,movingControls=0;
 const models=new Map();
 for(const [scale,indices] of groups){
   const G=BigInt(scale),a=a0/G,U=G*L/(B+2n),V=G*L/(B-2n);
   const words=Math.ceil(indices.at(-1)/32),eligible=new Uint32Array(words);
   for(const q of indices)eligible[(q-1)>>>5]|=1<<((q-1)&31);
   const tables=squareTables.map(({p,squares})=>{
     const P=BigInt(p),g=Number(G%P),A=Number(a%P),cs=[A];
     let power=1;
     for(let i=1;i<coefficients.length;i++){cs.push(Number(coefficients[i]%P)*power%p);power=power*g%p}
     const c=new Uint16Array(p);
     for(let q=0;q<p;q++){let h=0;for(let i=cs.length-1;i>=0;i--)h=(h*q+cs[i])%p;c[q]=h}
     return{p,squares,A,c};
   });
   for(let x=1;x<=inputLimit;x++){
     const X=BigInt(x);if(X===U||X===V)continue;
     inputTrials+=indices.length;
     const masks=tables.map(({p,squares,A,c})=>{
       const aFactor=(1+A*(x%p))%p,allowed=new Uint8Array(p);let count=0;
       for(let q=0;q<p;q++){
         allowed[q]=squares[aFactor*((1+q*(x%p))%p)%p*((1+c[q]*(x%p))%p)%p];count+=allowed[q];
       }
       const byOffset=new Uint32Array(p);let mask=0;
       for(let j=0;j<32;j++)mask|=allowed[j%p]<<j;
       for(let j=0;j<p;j++){byOffset[j]=mask;mask=(mask>>>1)|(allowed[(j+32)%p]<<31)}
       return{p,count,byOffset};
     }).sort((u,v)=>u.count*v.p-v.count*u.p);
     for(let w=0;w<words;w++){
       let bits=eligible[w];if(!bits)continue;
       for(const row of masks){bits&=row.byOffset[(32*w+1)%row.p];if(!bits)break}
       while(bits){
         const bit=bits&-bits,q=32*w+32-Math.clz32(bit);bits^=bit;modularSurvivors++;
         const k=G*BigInt(q),C=horner(coefficients,k,null),M=horner(regularPolynomial,k,null)/a;
         if(M===X){movingControls++;continue}
         const abc=[a,BigInt(q),C/G].sort((u,v)=>u<v?-1:1);
         const square=abc.reduce((z,t)=>z*(1n+t*X),1n),y=root(square);
         if(y*y!==square)continue;
         const key=abc.join(',');
         if(!models.has(key)){
           const known=[...new Set([U,V,M].map(String))];
           if(known.length<3)continue;
           for(const mark of known){
             const z=abc.reduce((v,t)=>v*(1n+t*BigInt(mark)),1n);
             if(root(z)**2n!==z)throw Error('Constructed mark control');
           }
           models.set(key,{B:Bnum,degree,k:String(k),scale:String(G),abc:abc.map(String),known,extra:[]});
         }
         models.get(key).extra.push([String(X),String(y)]);
       }
     }
   }
 }
 return {B:Bnum,degree,kLimit,inputLimit,validParameters,regularIntegral,inputTrials,modularSurvivors,movingControls,models:[...models.values()]};
}

const receipt=JSON.parse(readFileSync(new URL('odd-chebyshev-rectangle.json',import.meta.url),'utf8'));
const rows=[];
for(const degree of receipt.bounds.degrees){
  for(let B=receipt.bounds.bases[0];B<=receipt.bounds.bases[1];B++){
    const row=oddChebyshevSearch(B,degree,receipt.bounds.parameter[1],receipt.bounds.input[1]);
    const expected=receipt.rows.find(item=>item.degree===degree&&item.B===B);
    if(!isDeepStrictEqual(row,expected))throw Error('Rectangle changed for '+[B,degree]);
    rows.push(row);
  }
}
if(rows.length!==receipt.rows.length)throw Error('Rectangle coverage');
for(const expected of receipt.subsequentWholeCurves){
  const actual=genericCover(expected.abc);
  if(!isDeepStrictEqual({status:'complete',...actual},expected))throw Error('Whole curve changed for '+actual.abc);
}
console.log(JSON.stringify({rectangles:rows.length,regularIntegral:rows.reduce((s,r)=>s+r.regularIntegral,0),
  nonfixedTrials:rows.reduce((s,r)=>s+r.inputTrials,0),wholeCurves:receipt.subsequentWholeCurves.length}));
