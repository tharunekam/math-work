import {readFileSync} from 'node:fs';
import {integerSquareRoot} from '../common-pell-triples/verify.mjs';

function varyingFirst(polynomials,maximumB,maximumA,threshold=3){
 const polys=polynomials.filter(p=>p.xInQ.length>1||BigInt(p.xInQ[0])>0n).map(p=>p.xInQ.map(BigInt));
 if(polys.length!==8)throw Error('Expected eight positive Vieta abscissas');
 const pop=Array.from({length:256},(_,v)=>v.toString(2).replace(/0/g,'').length);
 const primes=[64];for(let p=3;p<=127;p+=2){let ok=true;for(let d=3;d*d<=p;d+=2)if(p%d===0){ok=false;break;}if(ok)primes.push(p);}
 const tables=primes.map(p=>{
   const P=BigInt(p),squares=new Uint8Array(p),T=new Uint8Array(p*p);
   for(let i=0;i<p;i++)squares[i*i%p]=1;
   const coefficients=polys.map(q=>q.map(v=>Number((v%P+P)%P)));
   for(let b=0;b<p;b++){const t=(4*b+1)%p,x=coefficients.map(cs=>cs.reduceRight((r,c)=>(r*t+c)%p,0));
     for(let a=0;a<p;a++){let mask=0;for(let j=0;j<8;j++)mask|=squares[(1+a*x[j])%p]<<j;T[b*p+a]=mask;}
   }
   return {p,T};
 });
 const models=[],gcd=(a,b)=>b?gcd(b,a%b):a;let pairs=0,possible=0;
 for(let b=1;b<=maximumB;b++){
   const B=BigInt(b),q=4n*B+1n,c=576n*B**3n+432n*B**2n+105n*B+8n;
   const exactX=polys.map(cs=>cs.reduceRight((r,t)=>r*q+t,0n));
   const row=tables.map(({p,T})=>({p,T,start:(b%p)*p}));
   for(let a=1;a<=maximumA;a++){
     if(a===b||BigInt(a)===c)continue;pairs++;
     let mask=255;for(const {p,T,start} of row){mask&=T[start+a%p];if(pop[mask]<threshold)break;}
     if(pop[mask]<threshold)continue;possible++;
     const A=BigInt(a),g=gcd(gcd(A,B),c),marks=new Set();
     for(let i=0;i<8;i++)if(mask&(1<<i)){
       const x=exactX[i],n=1n+A*x,y=integerSquareRoot(n);
       if(y*y===n)marks.add(String(x*g));
     }
     if(marks.size<threshold)continue;
     const abc=[A/g,B/g,c/g].sort((r,s)=>r<s?-1:1),[k,l,m]=abc;
     const regular=m-k-l;if(regular>0n&&regular%(k*l)===0n)marks.add(String(regular/(k*l)));
     const checked=[...marks].map(BigInt).sort((r,s)=>r<s?-1:1).map(x=>{const n=abc.reduce((v,k)=>v*(1n+k*x),1n),y=integerSquareRoot(n);
       if(y*y!==n)throw Error('Vieta triple verification');return [String(x),String(y)];});
     models.push({a,b,abc:abc.map(String),marks:checked});
   }
 }
 return {maximumB,maximumA,threshold,pairs,possible,models};
}

const points=JSON.parse(readFileSync(new URL('orbit-polynomials.json',import.meta.url),'utf8')).points;
const [maximumB=10000,maximumA=20000,threshold=3]=process.argv.slice(2).map(Number);
console.log(JSON.stringify(varyingFirst(points,maximumB,maximumA,threshold)));
