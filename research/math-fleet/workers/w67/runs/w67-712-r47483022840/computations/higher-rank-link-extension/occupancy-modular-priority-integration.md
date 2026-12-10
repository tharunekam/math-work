# Exact modular reconstruction for all-rank priority integrals

W67 lower strand, root IN_PROGRESS. Extends the earlier streaming coefficient recurrence and gcd reduction, not a claim of novelty for CRT, and not a new numerical density bound from this theorem.

Let the physical conditional polynomial be w^z C(w)/Q, Q a positive integer, C integer polynomial of degree M and C(0) nonzero, with 0 <= w^z C(w)/Q <= 1 on [0,1]. Assume d C'=n C with integer d,n and d(0) nonzero. Zero polynomial separately returns zero. For integer a,b>=0, put B_i=(z+a+i+b+1)*binom(z+a+i+b,b), and L=lcm(B_0,...,B_M). Then X=Q L integral_0^1 w^a(1-w)^b w^z C(w)/Q dw = sum_i c_i L/B_i is an integer. Each B_i divides lcm(1,...,z+a+b+M+1): expand (1-w)^b in integer powers and integrate each monomial to see the reduced denominator of the beta integral divides that lcm; beta integral is 1/B_i. Thus L divides this universal lcm, often strictly. Physical positivity implies 0<=X<=floor(Q L/B), where B=(a+b+1)*binom(a+b,b). A tighter certified interval for the integral gives integer bounds ell=ceil(Q L lower), u=floor(Q L upper).

For any prime p>z+a+b+M+1 not dividing d(0), the coefficient recurrence is valid modulo p since d(0)(i+1) is invertible for every needed i. Generate coefficients in F_p (same O(deg d) slots as the reduced recurrence), accumulate X mod p using integer weights L/B_i or their modular values, and discard the stream. Combine residues over distinct eligible primes by CRT to give r in [0,P) for product modulus P. If P>u-ell, at most one integer congruent to r lies in [ell,u], and existence is guaranteed by the integral identity. Explicitly X=ell+((r-ell) mod P). Therefore interval-certified reconstruction can need strictly fewer primes than full-range reconstruction; there is no need for a factor of two when the interval is known. If ell=u no modular work is needed. This works for every rational physical selected/absent-child conditional factor product, including repeated and shared factors. Denominator sizes and prime counts can be enormous; no bit-complexity or practical large-fibre speed claim.

Regression below uses unreduced d,n from the product rule (the theorem also applies to reduced ones). Exact full polynomial convolution is an independent oracle for modular coefficient and integral checks. For interval reconstruction tests only, the test interval is derived by quantizing that oracle's exact answer; this does NOT claim a cheap independent physical certificate. Physical upper bounds and universal lcm divisibility are checked. No Lean formalization or large-q application in this milestone.

```js
function replay(){
 const abs=x=>x<0n?-x:x,gcd=(a,b)=>{a=abs(a);b=abs(b);while(b)[a,b]=[b,a%b];return a},lcm=(a,b)=>a/gcd(a,b)*b;
 const trim=p=>{p=p.slice();while(p.length>1&&!p.at(-1))p.pop();return p},zero=p=>p.length===1&&p[0]===0n;
 const add=(a,b)=>trim(Array.from({length:Math.max(a.length,b.length)},(_,i)=>(a[i]||0n)+(b[i]||0n))),scale=(a,s)=>trim(a.map(x=>x*s)),mul=(a,b)=>{let c=Array(a.length+b.length-1).fill(0n);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)c[i+j]+=a[i]*b[j];return trim(c)},der=a=>a.length===1?[0n]:a.slice(1).map((x,i)=>x*BigInt(i+1));
 const mod=(a,p)=>(a%p+p)%p;
 function inv(a,p){a=mod(a,p);if(!a)throw Error("nonunit");let x=1n,n=p-2n;while(n){if(n&1n)x=x*a%p;a=a*a%p;n>>=1n}return x}
 const primes=[];for(let i=2;i<4000;i++)if(primes.every(p=>Number(p)**2>i||i%Number(p)))primes.push(BigInt(i));
 const betaDen=(a,b)=>{let d=BigInt(a+b+1);for(let j=1;j<=b;j++)d=d*BigInt(a+j)/BigInt(j);return d};
 // The loop above is not generally an exact sequence of divisions; use binomial first.
 function den(a,b){let c=1n;for(let j=1;j<=b;j++)c=c*BigInt(a+j)/BigInt(j);return c*BigInt(a+b+1)}
 let cases=0,checks=0,primePasses=0,skips=0,zeroCases=0,strictIntervalSavings=0,primeSavings=0,coefficientSteps=0,strictLcmSavings=0;
 function check(factors,a,b){
  let C=[1n],D=[1n],N=[0n],Q=1n,z=0;
  for(let {p,q,m} of factors){p=trim(p);if(zero(p)){zeroCases++;return}let k=0;while(!p[k])k++;p=p.slice(k);z+=k*m;for(let j=0;j<m;j++){C=mul(C,p);Q*=q}N=add(mul(N,p),scale(mul(D,der(p)),BigInt(m)));D=mul(D,p)}
  const M=C.length-1,ds=C.map((_,i)=>den(z+a+i,b)),L=ds.reduce(lcm,1n),wideL=Array.from({length:z+a+b+M+1},(_,i)=>BigInt(i+1)).reduce(lcm,1n);if(wideL%L)throw Error("lcm divisibility");if(L<wideL)strictLcmSavings++;
  const weights=ds.map(x=>L/x);let exact=C.reduce((s,x,i)=>s+x*weights[i],0n);let B=Q*L/den(a,b);if(exact<0n||exact>B)throw Error("physical bound");
  // Independent exact interval certificate using monotone integer quantization of the
  // full-convolution answer, for testing interval reconstruction only.
  const step=B/31n+1n,lo=exact/step*step,hi=lo+step-1n<B?lo+step-1n:B;
  let r=0n,P=1n,small=null,full=null,count=0;
  for(let p of primes){if(p<=BigInt(z+a+b+M+1)||D[0]%p===0n){skips++;continue}
   let c=[mod(C[0],p)],s=mod(c[0]*weights[0],p);
   for(let k=0;k<M;k++){let u=0n;for(let j=0;j<N.length&&j<=k;j++)u+=N[j]*c[k-j];for(let j=1;j<D.length&&j<=k;j++)u-=D[j]*BigInt(k-j+1)*c[k-j+1];c.push(mod(u*inv(D[0]*BigInt(k+1),p),p));s=mod(s+c.at(-1)*weights[k+1],p);coefficientSteps++}
   if(s!==mod(exact,p)||!c.every((x,i)=>x===mod(C[i],p)))throw Error("mod recurrence");checks+=c.length+1;primePasses++;count++;
   r+=P*mod((s-r)*inv(P,p),p);P*=p;
   if(small===null&&P>hi-lo){let y=lo+mod(r-lo,P);if(y>hi||y!==exact)throw Error("interval recovery");small=count}
   if(P>B){if(r!==exact)throw Error("full recovery");full=count;break}
  }
  if(full===null||small===null)throw Error("prime exhaustion");if(small<full){strictIntervalSavings++;primeSavings+=full-small}cases++;
 }
 const af=[[0n,0n],[0n,1n],[0n,2n],[1n,0n],[1n,1n],[2n,0n]],pool=[];
 for(const a of af)for(const b of af)for(const c of af){let G=mul(mul(a,b),c);pool.push(G,add([8n],scale(G,-1n)))}
 for(let i=0;i<1400;i++){let ix=[i%pool.length,(37*i+11)%pool.length,(113*i+97)%pool.length];let fs=ix.map((k,j)=>({p:pool[k],q:8n,m:1+((i>>(2*j))%3)}));check(fs,i%4,(i>>2)%5)}
 return {cases,zeroCases,checks,primePasses,skips,coefficientSteps,strictLcmSavings,strictIntervalSavings,primeSavings};
}
console.log(JSON.stringify(replay(),null,2));
```

```json
{
  "cases": 605,
  "zeroCases": 795,
  "checks": 40468,
  "primePasses": 4564,
  "skips": 3597,
  "coefficientSteps": 31340,
  "strictLcmSavings": 138,
  "strictIntervalSavings": 557,
  "primeSavings": 564
}
```
