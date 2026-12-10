# Minimal-order logarithmic-derivative recurrence for all-rank priority integration

W67 repeated-fibre lower strand; root IN_PROGRESS. This strengthens the previously published streaming recurrence (8f935bcefc3fb00187aa7d2111753ec99833690d), not an independent extremal upper bound or a claim of novelty in polynomial arithmetic.

After stripping powers of w, let C=prod A_i^m_i, D=prod distinct A_i and N=sum m_i A_i' prod_{j!=i} A_j, with D C'=N C. All A_i have nonzero constant; coefficients are integers after rational denominator clearing. In characteristic zero take G a primitive integer representative of gcd(D,N) in Q[w] (when N=0 use the primitive part of D). Gauss's lemma gives exact integer quotients d=D/G and n=N/G. Cancellation in Q[w] yields d C'=n C and d(0)!=0. The coefficient recurrence from the earlier theorem applies verbatim with d,n. The order now equals deg rad(C), the degree of the product of distinct irreducible factors of C over Q, rather than the sum of degrees of distinct input polynomials.

Proof of minimality: factor C=c prod p_i^e_i over Q[w]. Its logarithmic derivative is sum e_i p_i'/p_i. Each p_i is separable in characteristic zero; modulo p_i, after multiplying by prod p_j the numerator is e_i p_i' prod_{j!=i} p_j, nonzero in Q[w]/(p_i). Thus no factor p_i cancels, and the reduced denominator is a nonzero scalar times rad(C). Any polynomial identity E C'=F C with E nonzero must have rad(C) dividing E, by coprimality of the reduced numerator and denominator. Consequently this is the minimal possible denominator degree among first-order identities of this form (not a lower bound on all integration algorithms). Constant C uses order zero. The case of stripped w powers and rational denominators is unchanged.

Incremental reduction: maintain a reduced ratio n/d=C'/C. On multiplying by A^m form D_new=d A, N_new=n A + m d A', and cancel their polynomial gcd immediately. This may avoid constructing the old larger unreduced denominator at all. Primitive pseudoremainders compute gcd over Q without rational coefficient expansion. All recurrence divisions are exact; signs require exact arithmetic. Storage is O(deg rad(C)) coefficient slots, not a bit-complexity claim. Gcd setup can outweigh savings for small products. The theorem applies to any rational selected/absent-child priority product, including differing physical factors sharing irreducibles and proportional factors. No large-q application, Lean verdict or new density gain claimed from this theorem.

## Exact executable regression

Run the JS below in Node.js. Full convolution, independent radical computed as C/gcd(C,C'), both reduced identities, direct and incremental reduction, exact coefficients, and beta-weighted integrals are compared. Include rational physical blocking/nonblocking factors (their positive denominators cancel in the log derivative and are common to the integral comparison), signed factors, multiplicities, common factors, zero and shifted cases. Coefficient regression stores all coefficients for comparison, unlike the earlier ring-buffer implementation.

```js
function replay(){
 const abs=x=>x<0n?-x:x,gcd=(a,b)=>{a=abs(a);b=abs(b);while(b)[a,b]=[b,a%b];return a},lcm=(a,b)=>a/gcd(a,b)*b;
 const trim=p=>{p=p.slice();while(p.length>1&&!p.at(-1))p.pop();return p},zero=p=>p.length===1&&p[0]===0n;
 const scale=(a,s)=>trim(a.map(x=>x*s)),add=(a,b)=>trim(Array.from({length:Math.max(a.length,b.length)},(_,i)=>(a[i]||0n)+(b[i]||0n))),mul=(a,b)=>{let c=Array(a.length+b.length-1).fill(0n);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)c[i+j]+=a[i]*b[j];return trim(c)},der=a=>a.length===1?[0n]:a.slice(1).map((x,i)=>x*BigInt(i+1));
 const eq=(a,b)=>a.length===b.length&&a.every((x,i)=>x===b[i]);
 function prim(a){a=trim(a);if(zero(a))return a;let d=a.reduce(gcd,0n);if(a.at(-1)<0n)d=-d;return a.map(x=>x/d)}
 function prem(a,b){while(!zero(a)&&a.length>=b.length){let k=a.length-b.length,t=a.at(-1);a=prim(add(scale(a,b.at(-1)),[...Array(k).fill(0n),...scale(b,-t)]))}return a}
 function pgcd(a,b){a=prim(a);b=prim(b);while(!zero(b))[a,b]=[b,prem(a,b)];return a}
 function div(a,b){if(zero(b))throw Error("zero divisor");let q=Array(Math.max(1,a.length-b.length+1)).fill(0n);a=a.slice();while(!zero(a)&&a.length>=b.length){let k=a.length-b.length;if(a.at(-1)%b.at(-1))throw Error("inexact leading division");let t=a.at(-1)/b.at(-1);q[k]=t;a=add(a,[...Array(k).fill(0n),...scale(b,-t)])}if(!zero(a))throw Error("remainder");return trim(q)}
 function cancel(D,N){let G=pgcd(D,N),d=div(D,G),n=div(N,G);if(!eq(mul(d,G),D)||!eq(mul(n,G),N))throw Error("cancellation");return [d,n]}
 function coefficients(D,N,c0,M){if(D[0]===0n)throw Error("zero constant");const c=[c0];for(let n=0;n<M;n++){let x=0n;for(let j=0;j<N.length&&j<=n;j++)x+=N[j]*c[n-j];for(let j=1;j<D.length&&j<=n;j++)x-=D[j]*BigInt(n-j+1)*c[n-j+1];let d=D[0]*BigInt(n+1);if(x%d)throw Error("inexact coefficient");c.push(x/d)}return c}
 function integral(c,z,b){let ds=c.map((_,i)=>{let d=1n;for(let j=1;j<=b+1;j++)d*=BigInt(z+i+j);return d});let L=ds.reduce(lcm,1n),fact=1n;for(let i=1;i<=b;i++)fact*=BigInt(i);let num=c.reduce((x,v,i)=>x+v*(L/ds[i])*fact,0n),g=gcd(num,L);return [num/g,L/g]}
 let cases=0,coefficientChecks=0,integralChecks=0,strictOrderReductions=0,orderSaved=0,maxOldOrder=0,maxNewOrder=0,identityChecks=0,incrementalChecks=0,physicalCases=0,zeroCases=0;
 function check(factors,physical=false){let C=[1n],D=[1n],N=[0n],d=[1n],n=[0n],z=0,seen=new Map();
   for(let {p,m} of factors){if(!m)continue;p=trim(p);if(zero(p)){zeroCases++;return}let i=0;while(!p[i])i++;z+=i*m;p=p.slice(i);for(let j=0;j<m;j++)C=mul(C,p);if(p.length===1)continue;let k=p.join(","),v=seen.get(k);if(v)v.m+=m;else seen.set(k,{p,m})}
   for(let {p,m} of seen.values()){N=add(mul(N,p),scale(mul(D,der(p)),BigInt(m)));D=mul(D,p);[d,n]=cancel(mul(d,p),add(mul(n,p),scale(mul(d,der(p)),BigInt(m))));if(!eq(mul(n,D),mul(N,d)))throw Error("incremental ratio");incrementalChecks++}
   let [dd,nn]=cancel(D,N);if(!eq(mul(dd,der(C)),mul(nn,C))||!eq(mul(d,der(C)),mul(n,C)))throw Error("identity");identityChecks+=2;
   let radical=div(C,pgcd(C,der(C)));if(!eq(prim(dd),prim(radical))||!eq(prim(d),prim(radical)))throw Error("minimal radical");identityChecks+=2;
   let co=coefficients(dd,nn,C[0],C.length-1),ci=coefficients(d,n,C[0],C.length-1);if(!eq(co,C)||!eq(ci,C))throw Error("coefficients");coefficientChecks+=2*C.length;
   for(let [a,b] of [[0,0],[1,2],[3,1]]){let x=integral(C,z+a,b),y=integral(co,z+a,b);if(!eq(x,y))throw Error("integral");integralChecks++}
   cases++;if(physical)physicalCases++;let old=D.length-1,now=dd.length-1;if(now<old)strictOrderReductions++;orderSaved+=old-now;maxOldOrder=Math.max(maxOldOrder,old);maxNewOrder=Math.max(maxNewOrder,now);
 }
 const affine=[[1n,1n],[1n,-1n],[2n,1n],[2n,-1n],[3n,2n],[3n,-2n],[1n,0n],[0n,1n]];
 const ps=[];for(let i=0;i<affine.length;i++)for(let j=0;j<affine.length;j++)ps.push(mul(affine[i],affine[j]));
 for(let i=0;i<ps.length;i++)for(let j=0;j<ps.length;j++){let p=ps[i],q=ps[j],a=affine[(i+j)%affine.length];check([{p,m:1+i%3},{p:q,m:1+j%3},{p:scale(mul(p,a),2n),m:1}])}
 // Physical factors: independent nonblocking products with rational affine
 // factors in [0,1]; denominator 2^length is irrelevant to the log derivative.
 const af=[[0n,0n],[0n,1n],[0n,2n],[1n,0n],[1n,1n],[2n,0n]];
 const pool=[];for(let a of af)for(let b of af)for(let c of af){let G=mul(mul(a,b),c);pool.push(G,add([8n],scale(G,-1n)))}
 for(let i=0;i<1500;i++){let ix=[i%pool.length,(37*i+11)%pool.length,(113*i+97)%pool.length];check(ix.map((k,j)=>({p:pool[k],m:1+((i>>(2*j))%3)})),true)}
 return {cases,physicalCases,zeroCases,coefficientChecks,integralChecks,identityChecks,incrementalChecks,strictOrderReductions,orderSaved,maxOldOrder,maxNewOrder};
}
console.log(JSON.stringify(replay(),null,2));
```

```json
{
  "cases": 4754,
  "physicalCases": 658,
  "zeroCases": 842,
  "coefficientChecks": 85244,
  "integralChecks": 14262,
  "identityChecks": 19016,
  "incrementalChecks": 12604,
  "strictOrderReductions": 4009,
  "orderSaved": 9446,
  "maxOldOrder": 7,
  "maxNewOrder": 6
}
```
