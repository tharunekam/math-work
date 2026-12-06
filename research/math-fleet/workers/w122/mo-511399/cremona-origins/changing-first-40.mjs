import { readFileSync } from 'node:fs';
import { root,mod,inv,factor,modroots } from '../projective-grids/complete-three-fibers.mjs';

function validateFactors(row,primes,checked) {
  function modPow(a,e,m) {
    let r=1n;
    for(;e;e/=2n,a=a*a%m)if(e%2n)r=r*a%m;
    return r;
  }
  function gcd(a,b) {while(b)[a,b]=[b,a%b];return a<0n?-a:a}
  function isPrime(p) {
    if(checked.has(p))return;
    if(p<2n)throw Error('Invalid prime factor');
    if(p<1000n) {
      for(let d=2n;d*d<=p;d++)if(p%d===0n)throw Error('Composite factor');
    }else{
      const proof=primes[String(p)];if(!proof)throw Error('Missing primality certificate');
      const factors=proof.factors.map(BigInt);
      if(factors.some(q=>q<2n||q>=p)||factors.reduce((a,b)=>a*b,1n)!==p-1n)throw Error('Lucas factorization');
      for(const q of new Set(factors)){
        isPrime(q);
        const pair=proof.witnesses.find(v=>BigInt(v[0])===q);
        if(!pair)throw Error('Missing Lucas witness');
        const a=BigInt(pair[1]);
        if(modPow(a,p-1n,p)!==1n||gcd(modPow(a,(p-1n)/q,p)-1n,p)!==1n)throw Error('Lucas witness');
      }
    }
    checked.add(p);
  }
  const n=BigInt(row.i),B=3n*n,s=B*B,b=12n*n*n-1n,M=B*(s-4n),c=M*M*b**3n+3n*B*M*b*b+3n*(s-1n)*b+1n;
  if(String(b)!==row.b||String(c)!==row.c)throw Error('Family specialization');
  const gaps=[b-1n,c-1n,c-b];
  for(let i=0;i<3;i++){
    const factors=row.f[i].map(BigInt);
    if(factors.reduce((a,b)=>a*b,1n)!==gaps[i])throw Error('Coefficient difference factorization');
    factors.forEach(isPrime);
  }
}
function localTwists(row) {
 const b=BigInt(row.b),c=BigInt(row.c),supports=row.f.map(f=>new Set(f));
 let all=[[1n,1n,1n]];
 for(const p of new Set(row.f.flat())) {
   const z=BigInt(p),pairs=[[0,1],[0,2],[1,2]].filter(([i,j],h)=>supports[h].has(p)&&[i,j].every(k=>[1n,b,c][k]%z!==0n));
   const next=all.slice();
   for(const r of all)for(const [i,j] of pairs){const v=r.slice();v[i]*=z;v[j]*=z;next.push(v)}
   all=next;
 }
 const initial=all.length;
 const tests=[64,81,125,49,121,169,289,361,529,841,961,1369,...new Set(row.f.flat().filter(p=>BigInt(p)<=5500n).map(Number))];
 for(const m of tests) {
   const M=BigInt(m),coeff=[1n,b,c].map(k=>Number(k%M)),cache=new Map();
   const mask=(i,d)=>{const v=Number(d%M),key=v*3+i;if(cache.has(key))return cache.get(key);const possible=new Uint8Array(m);for(let k=0;k<m;k++)possible[v*(k*k%m)%m]=1;let bits=0n;
     for(let k=m-1;k>=0;k--)bits=bits*2n+BigInt(possible[(coeff[i]*k+1)%m]);cache.set(key,bits);return bits};
   all=all.filter(r=>(mask(0,r[0])&mask(1,r[1])&mask(2,r[2]))!==0n);
 }
 return {i:row.i,b:row.b,c:row.c,initial,t:all.map(r=>r.map(String))};
}
function congruenceLines(d,k) {
  let lines=[[1n,0n]];
  for(const [prime,e] of factor(Number(k))) {
    const p=BigInt(prime), choices=[[1n,[0n]]];
    for(let j=1;j<=e;j++) {
      const m=p**BigInt(2*j), roots=modroots(d,p,2*j);
      if(roots.length) choices.push([m,roots]);
    }
    const next=[];
    for(const [n,z] of lines) for(const [m,roots] of choices) for(const t of roots) {
      const lift=m===1n?0n:mod((t-z)*inv(n,m),m);
      next.push([n*m,z+n*lift]);
    }
    lines=next;
  }
  return lines;
}


function boundedCurve(model,H) {
 const b=BigInt(model.b),c=BigInt(model.c),intercept=(b+1n)/2n,k=(b-1n)/2n,cap=10n**BigInt(H),maxU=b*cap+intercept,marks=new Map();
 let lines=0,convergents=0,normSolutions=0,integerAbscissas=0;
 function consider(u,v,D){
   if(u<=0n||v<0n||u*u-D*v*v!==k*k)throw Error('Norm validation');
   if(u<intercept||u>maxU)return;normSolutions++;
   if((u-intercept)%b!==0n)return;integerAbscissas++;
   const x=(u-intercept)/b,f=(1n+x)*(1n+b*x)*(1n+c*x),y=root(f);
   if(y*y===f)marks.set(String(x),String(y));
 }
 for(const twist of model.t){
  const D=b*BigInt(twist[2]),s=root(D);
  if(s*s===D){for(let h=1n;h<=k;h++)if(k*k%h===0n){const j=k*k/h;if((h+j)%2n===0n&&(j-h)%(2n*s)===0n)consider((h+j)/2n,(j-h)/(2n*s),D)}continue}
  for(const [m,z] of congruenceLines(D,k)){
   const g=k/root(m),maxDen=maxU/(s*g);
   lines++;let p=-z,q=m,sg=1n,A=1n,B=0n,C=0n,E=1n;
   for(;;){
    const h=p+s+(q<0n?1n:0n);let a=h/q;if(h%q&&(h<0n)!==(q<0n))a--;
    [A,B,C,E]=[A*a+B,A,C*a+E,C];convergents++;
    if(C>maxDen)break;
    p=a*q-p;q=(D-p*p)/q;sg=-sg;
    if(q!==sg||C<=0n)continue;
    const u=g*(m*A+z*C);if(u>0n)consider(u,g*C,D);
   }
  }
 }
 const solutions=[...marks].sort((a,b)=>BigInt(a[0])<BigInt(b[0])?-1:1);return {twists:model.t.length,lines,convergents,normSolutions,integerAbscissas,solutions};
}
function verify(data) {
  const checked=new Set(),totals={twists:0,lines:0,convergents:0,normSolutions:0,integerAbscissas:0};
  if(data.rows.length!==40||data.receipts.length!==40)throw Error('Missing specialization');
  for(let i=1;i<=40;i++) {
    const row=data.rows[i-1];
    if(row.i!==i)throw Error('Specialization order');
    validateFactors(row,data.primes,checked);
    const result={i,...boundedCurve(localTwists(row),1500)};
    if(JSON.stringify(result)!==JSON.stringify(data.receipts[i-1]))throw Error('Mismatched receipt at '+i);
    const n=BigInt(i),b=BigInt(row.b),c=BigInt(row.c),B=3n*n,s=B*B;
    const expected=[0n,s-2n*B,s+2n*B,4n*s-7n,(c-b-1n)/b];
    if(i===1)expected.push(237629n);
    expected.sort((a,b)=>a<b?-1:1);
    if(String(result.solutions.map(r=>r[0]))!==String(expected))throw Error('Unexpected integral solution');
    for(const key of Object.keys(totals))totals[key]+=result[key];
  }
  if(JSON.stringify(totals)!==JSON.stringify(data.totals))throw Error('Totals');
  return {curves:40,heightExponent:1500,positiveInputs:161,totals};
}
const input=JSON.parse(readFileSync(new URL('./changing-first-40-certificate.json',import.meta.url),'utf8'));
console.log(JSON.stringify(verify(input),null,2));
