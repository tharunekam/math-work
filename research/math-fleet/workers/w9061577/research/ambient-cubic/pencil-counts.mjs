// Node.js 18+. Coordinates are coefficient vectors in F_5[t] modulo the displayed monic.
function pointCount(p,monic){const d=monic.length,Q=p**d,M=x=>(x%p+p)%p,digits=Array.from({length:Q},(_,x)=>Array.from({length:d},(_,i)=>Math.floor(x/p**i)%p)),enc=x=>x.reduceRight((a,v)=>a*p+M(v),0);
 const mul=(a,b)=>{const w=Array(2*d-1).fill(0);for(let i=0;i<d;i++)for(let j=0;j<d;j++)w[i+j]+=digits[a][i]*digits[b][j];for(let k=2*d-2;k>=d;k--)for(let i=0;i<d;i++)w[k-d+i]-=w[k]*monic[i];return enc(w.slice(0,d));};
 const plus=(a,b)=>enc(digits[a].map((v,i)=>v+digits[b][i])),neg=a=>enc(digits[a].map(v=>-v)),V=Array(Q).fill(0),C=Array(Q).fill(0);
 for(let x=0;x<Q;x++){const c=mul(mul(x,x),x);C[c]++;V[plus(c,neg(x))]++;}
 let aff=0,bin=0;for(let i=0;i<Q;i++)for(let j=0;j<Q;j++){const s=plus(i,j);aff+=V[i]*V[j]*V[plus(210768%p,neg(s))];if(s===neg(1))bin+=C[i]*C[j];}
 const inf=bin+C[neg(1)],total=aff+inf;
 return{p,d,q:Q,affine:aff,infinite:inf,total,trace:(total-1-Q*Q)/Q};}

const extensions=[[0],[-2,0],[-3,-1,0]];
for(const coefficients of extensions.slice(1)){
 const values=Array.from({length:5},(_,r)=>coefficients.reduceRight((s,c)=>((s*r+c)%5+5)%5,1));
 if(values.includes(0))throw Error('reducible quadratic or cubic');
}
const surface=extensions.map(coefficients=>pointCount(5,coefficients));
const N=210768n;
function goodReduction(a,b,p){const P=BigInt(p),mod=n=>(n%P+P)%P;if(mod(4n*a**3n+27n*b*b)===0n)throw Error('bad reduction');let count=1;for(let x=0n;x<P;x++)for(let y=0n;y<P;y++)if(mod(y*y-x**3n-a*x-b)===0n)count++;return [p,count];}
const j=6n,r=1n,A=6n*r*r-2n;
const fixedSum=[5,7].map(p=>goodReduction(-36n*j*j,216n*j**3n*(N-2n*j**3n+2n*j),p));
const fixedDifference=[5,7].map(p=>goodReduction(6n*A,-2n*A**3n-27n*N**2n+4n,p));
const result={extensions,surface,fixedSum6:fixedSum,fixedDifference1:fixedDifference};
console.log(JSON.stringify(result,null,2));
