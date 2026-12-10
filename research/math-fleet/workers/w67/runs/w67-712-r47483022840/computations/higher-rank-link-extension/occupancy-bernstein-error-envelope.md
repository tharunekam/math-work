# All-rank two-sided degree-capped Bernstein error envelopes

Disjoint W67 repeated-fibre lower construction; root IN_PROGRESS. Extends occupancy-degree-capped-bernstein.md (blob ad099467ffc74a38d424a32e4e1af1a07efb2b56). This gives a certified integrated error estimate for arbitrary per-factor caps, without constructing the full-degree product.

Write w=1-t, 0<=t<=1, G=sum_{j=0}^m e_j w^j with e_j>=0 and A=sum e_j<=1. The exact blocking factor is H=1-G. For 1<=L<=m let T=sum_{j>L} e_j and M=sum_{j>L}(j-L)e_j. Define the previous lower cap P=1-sum_{j<=L} e_j w^j - T w^L and the new upper cap Q=1-sum_{j<=L} e_j w^j. Then P<=H<=Q, 0<=P<=Q<=1. Both have nonnegative raw degree-L Bernstein coefficients bounded by the binomial coefficients: Q_i=binom(L,i)-sum_{j<=L}e_j binom(L-j,i), P_i=Q_i-T*1_{i=0}. This also follows from the preceding cap formula. Lower caps increase and upper caps decrease under degree elevation, because P_(L+1)-P_L=T*t*w^L and Q_L-Q_(L+1)=e_(L+1)*w^(L+1). Both equal H at full degree.

The exact pointwise error is H-P=sum_{j>L} e_j w^L(1-w^(j-L)). For each exponent h>=1, 1-w^h=t*sum_{v=0}^{h-1}w^v<=h*t and 1-w^h<=1-w^(m-L). Hence
    0 <= H-P <= min(T*w^L*(1-w^(m-L)), M*t*w^L).
This is stronger than the naive upper-lower difference T*w^L except at degenerate endpoints. For any nonnegative polynomial K, integrate the two bounds separately and take their minimum:
    E(K;L,m,T,M)=min(T*(J_K(L,0)-J_K(m,0)), M*J_K(L,1)),
where for K=sum_{i=0}^d c_i t^i w^(d-i),
    J_K(a,b)=int_0^1 K*w^a*t^b = sum_i c_i*(i+b)!*(d-i+a)!/(d+a+b+1)!.
The extra high power appears only in beta moment evaluation; it need not be convolved into K. The tail moments T and M can be computed from A=G(0) and G'_w(1)=sum_j j e_j, together with the first L+1 coefficients. For the affine primitive product, G'_w(1) is obtained in O(m) operations by the product rule, without dividing by a potentially zero endpoint. Truncated coefficient multiplication uses O(mL) time and O(L) storage.

For a product of blocking factors H_i and any nonnegative common factor K, let P_i,Q_i be their independent caps. The exact telescoping identity is
    prod_i H_i-prod_i P_i = sum_i (H_i-P_i) prod_{j<i}P_j prod_{j>i}H_j.
Thus with K_i=K prod_{j<i}P_j prod_{j>i}Q_j,
    int K prod P_i <= int K prod H_i <= int K prod P_i + sum_i E(K_i;L_i,m_i,T_i,M_i)
    <= int K prod Q_i.
The last inequality follows from E(K_i)<=int K_i*(Q_i-P_i) and the corresponding exact telescoping identity for Q versus P. The ordering is arbitrary; one may minimize the upper certificate over orders. Prefix and suffix products give all K_i with capped degree at most deg K+sum L_i. This bounds the error of any term in the all-rank exact conditional formula (both selected and absent child), then by summation bounds total error. It does not yield an upper bound on the extremal density: this is an upper bound on the conditional integral of the fixed construction only. It permits choosing cap budgets with rigorous a posteriori error, or replacing a term by its exact integral when needed. No large-q numerical improvement or Lean kernel credit is claimed here.

Regression uses exact scaled integer coefficients for monotone primitives in {0,1/2,1}; each factor is scaled by 2^m, which cancels on both sides. Exhaustive lists of lengths 1..5, all cap levels, three nonnegative test weights, then deterministic three-factor products. Independent full-degree complement is compared to the capped formulas, all degree-elevated coefficients and integrated error enclosures. The replay is literal:

```js
function replay(){
 const bin=(n,k)=>{if(k<0||k>n)return 0n;let r=1n;for(let j=1;j<=k;j++)r=r*BigInt(n-j+1)/BigInt(j);return r};
 const mul=(a,b)=>{let c=Array(a.length+b.length-1).fill(0n);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)c[i+j]+=a[i]*b[j];return c};
 const fac=[1n];for(let n=1;n<=40;n++)fac.push(fac[n-1]*BigInt(n));
 const I=(a,w=0,t=0)=>{let d=a.length-1;return [a.reduce((s,v,i)=>s+v*fac[i+t]*fac[d-i+w],0n),fac[d+w+t+1]]};
 const add=(a,b)=>[a[0]*b[1]+b[0]*a[1],a[1]*b[1]],sub=(a,b)=>[a[0]*b[1]-b[0]*a[1],a[1]*b[1]],scale=(a,c)=>[a[0]*c,a[1]],le=(a,b)=>a[0]*b[1]<=b[0]*a[1],min=(a,b)=>le(a,b)?a:b;
 const opts=[];for(let a=0n;a<=2n;a++)for(let b=0n;b<=a;b++)opts.push([a,b]);
 function cap(F,L){let n=F.length,e=F.reduce((p,[a,b])=>mul(p,[b,a-b]),[1n]),D=2n**BigInt(n),T=e.slice(L+1).reduce((a,b)=>a+b,0n),M=e.slice(L+1).reduce((a,b,j)=>a+b*BigInt(j+1),0n);
  const lo=Array.from({length:L+1},(_,i)=>D*bin(L,i)-e.slice(0,L+1).reduce((s,x,j)=>s+x*bin(L-j,i),0n)-T*bin(0,i));
  const hi=lo.map((x,i)=>x+(i===0?T:0n));
  const exact=Array.from({length:n+1},(_,i)=>D*bin(n,i)-e.reduce((s,x,j)=>s+x*bin(n-j,i),0n));
  return {n,L,T,M,lo,hi,exact,D};
 }
 function err(c,K){return min(scale(sub(I(K,c.L),I(K,c.n)),c.T),scale(I(K,c.L,1),c.M))}
 let factors=0,levels=0,coefChecks=0,weightedChecks=0,strictUpper=0,strictMoment=0,productChecks=0,strictProduct=0,roster=[];
 function check(F){let prev=null;for(let L=1;L<=F.length;L++){let c=cap(F,L),{lo,hi,exact,n,D}=c,elo=lo,ehi=hi;for(let j=L;j<n;j++){elo=mul(elo,[1n,1n]);ehi=mul(ehi,[1n,1n])}for(let i=0;i<=n;i++){if(elo[i]<0n||elo[i]>exact[i]||exact[i]>ehi[i]||ehi[i]>D*bin(n,i))throw Error("enclosure");coefChecks++}if(prev){let a=mul(prev.lo,[1n,1n]),b=mul(prev.hi,[1n,1n]);if(lo.some((v,i)=>v<a[i]||hi[i]>b[i]))throw Error("hierarchy")}
 for(const K of [[1n],[1n,2n,1n],[0n,1n,3n]]){let gap=sub(I(mul(exact,K)),I(mul(lo,K))),wide=sub(I(mul(hi,K)),I(mul(lo,K))),tail=scale(sub(I(K,L),I(K,n)),c.T),moment=scale(I(K,L,1),c.M),bound=err(c,K);if(!le(gap,bound)||!le(bound,wide)||gap[0]<0n)throw Error("weighted error");if(!le(wide,bound))strictUpper++;if(!le(tail,moment))strictMoment++;weightedChecks++}
 if(n<=3)roster.push(c);prev=c;levels++}factors++}
 function go(F,n){if(!n){check(F);return}for(const o of opts)go([...F,o],n-1)}
 for(let n=1;n<=5;n++)go([],n);
 for(let i=0;i<12000;i++){const cs=[roster[i%roster.length],roster[(i*37+17)%roster.length],roster[(i*113+51)%roster.length]],K=[1n,2n];let low=cs.reduce((p,c)=>mul(p,c.lo),K),high=cs.reduce((p,c)=>mul(p,c.hi),K),exact=cs.reduce((p,c)=>mul(p,c.exact),K);
 let bound=[0n,1n];for(let j=0;j<cs.length;j++){let others=cs.reduce((p,c,k)=>k===j?p:mul(p,k<j?c.lo:c.hi),K);bound=add(bound,err(cs[j],others))}
 let gap=sub(I(exact),I(low)),wide=sub(I(high),I(low));if(!le(gap,bound)||!le(bound,wide)||gap[0]<0n)throw Error("product error");if(!le(wide,bound))strictProduct++;productChecks++}
 return {factors,levels,coefChecks,weightedChecks,strictUpper,strictMoment,productChecks,strictProduct};
}
console.log(JSON.stringify(replay(),null,2));
```

## Executed receipt

```json
{
  "factors": 9330,
  "levels": 44790,
  "coefChecks": 262020,
  "weightedChecks": 134370,
  "strictUpper": 21870,
  "strictMoment": 15114,
  "productChecks": 12000,
  "strictProduct": 4893
}
```
