# Exact positive Bernstein convolution for the all-rank excess-class formula

Disjoint repeated-fibre lower strand; root IN_PROGRESS. This is a constructive, cancellation-free integration identity for the earlier conditional probability formula (occupancy-gap-two-exact-class-count.md and occupancy-exact-absent-repair.md), not an optimal density formula.

For a polynomial probability P(y), use the unnormalized Bernstein representation of degree m: P(y)=sum_j a_j y^j(1-y)^(m-j). A nonblocking competitor has nonnegative affine endpoint values a,b, hence raw coefficients (a,b); a constant factor may instead be represented at degree zero. Products of such representations are ordinary coefficient convolutions (degrees add). If 0<=a_j<=binom(m,j), the complement has raw coefficients binom(m,j)-a_j, also nonnegative. The coefficient bound is preserved under products of probability polynomials by Vandermonde's identity, since the convolution of the upper coefficient vectors is the binomial vector of the sum degree. The empty product has degree zero and coefficient one.

For each excess class u, construct the nonblocking F_u by convolution of the elementary competitor polynomials. The blocking polynomial 1-F_u therefore also has nonnegative raw coefficients. Condition on a configuration of proper excess classes: multiply their F_u or 1-F_u according to their statuses, then multiply 1-F_e for each eligible parent extension e whose proper classes are all nonblocking. The resulting summand P_T has raw nonnegative coefficients. Importantly, it is unnecessary to elevate the degree to the global number of competitors: classes not occurring in the summand need not contribute at all, and constant elementary factors need no degree. Sum the following exact integral separately for each configuration T, of its own degree m_T:

    integral_0^1 P_T(y) dy = sum_j a_(T,j) j! (m_T-j)!/(m_T+1)!.

This is exact via the elementary beta integral. All arithmetic is nonnegative rational, avoiding the signed cancellation of direct parent inclusion-exclusion. The same factorization holds for selected and absent branches, with the previously established affine nonblocking probabilities and eligible parent set. Ineligible parents are omitted; empty classes have F=1. For gap two, identical central coordinate multiplicities permit the same count-state grouping and binomial factors as before, and polynomials with multiplicity can be powered by convolution. Complexity may still be prohibitive for large degree or many states; no claim of polynomial-time integration in all parameters.

Regression uses distinct labelled occupancy vectors, arbitrary rational competitor probabilities, both selected and absent branches, q=2..4, r=3..7 within the tested ranges, and gap up to four. It compares the exact nonnegative convolution integral with independently enumerated signed parent inclusion-exclusion (each parent-selection intersection is a product over its union of distinct competitors). All equalities checked in integer arithmetic with common denominator 5^N (N+1)!, N the actual number of relevant competitors. Constant factors have degree zero, and each term uses its own denominator and degree. This theorem was not used to credit the separate widened 64-bin numerical bound; exact convolution at its large q is not yet evaluated. No Lean verdict for the probability theorem, no exact limiting-density closed case.

## Literal executable replay (Node.js)

```js
function checks(){
 const D=5n,fac=[1n];for(let i=1;i<=150;i++)fac.push(fac[i-1]*BigInt(i));
 const bin=(n,j)=>fac[n]/fac[j]/fac[n-j],key=x=>x.join(","),le=(x,y)=>x.every((v,i)=>v<=y[i]),sum=x=>x.reduce((a,b)=>a+b,0),zero=x=>x.every(v=>v===0);
 function* comps(n,q,a=[]){if(q===1){yield [...a,n];return}for(let i=0;i<=n;i++)yield* comps(n-i,q-1,[...a,i])}
 const wt=(x,r)=>fac[r]/x.reduce((z,v)=>z*fac[v],1n);
 const P=(a,b)=>({a:a===b?[a]:[a,b],d:D});
 const one={a:[1n],d:1n};
 function mul(x,y){let a=Array(x.a.length+y.a.length-1).fill(0n);for(let i=0;i<x.a.length;i++)for(let j=0;j<y.a.length;j++)a[i+j]+=x.a[i]*y.a[j];return {a,d:x.d*y.d}}
 function complement(x){let n=x.a.length-1,a=x.a.map((v,j)=>x.d*bin(n,j)-v);if(a.some(v=>v<0n))throw Error("negative Bernstein coefficient");return {a,d:x.d}}
 function integral(x,N){let n=x.a.length-1,d=D**BigInt(N);if(n>N||d%x.d)throw Error("degree/denominator");let t=x.a.reduce((s,v,j)=>s+v*fac[j]*fac[n-j],0n);return t*(fac[N+1]/fac[n+1])*(d/x.d)}
 let tests=0,termChecks=0,ieTerms=0,strictReduction=0,zeroEligibility=0,maxN=0,maxTermDegree=0,examples=[];
 for(let q=2;q<=4;q++)for(let r=3;r<=(q===2?7:q===3?5:4);r++)for(let g=1;g<=(q===2?4:q===3?3:2);g++){
  const children=[...comps(r,q)],extensions=[...comps(g,q)], weights=children.map(c=>wt(c,r));
  for(let a of children)for(let selected of [true,false]){
   const wa=wt(a,r),eligible=extensions.filter(e=>selected||children.every((c,i)=>!le(c,a.map((v,j)=>v+e[j]))||weights[i]>=wa));
   if(!eligible.length)zeroEligibility++;
   let competitors=[],classMap=new Map();
   for(let i=0;i<children.length;i++){
    let c=children[i];if(key(c)===key(a))continue;let u=c.map((v,j)=>Math.max(v-a[j],0));
    if(!eligible.some(e=>le(u,e)))continue;
    let pc=BigInt((c.reduce((s,v,j)=>s+(j+2)*v*v,0)+r+g)%6),w=weights[i];
    let p=selected?(w<wa?P(D-pc,D-pc):w===wa?P(D,D-pc):P(D,D)):(w===wa?P(D-pc,0n):P(D-pc,D-pc));
    let C={u,p};competitors.push(C);let k=key(u);if(!classMap.has(k))classMap.set(k,{u,p:one});let z=classMap.get(k);z.p=mul(z.p,p);
   }
   let N=competitors.length;maxN=Math.max(maxN,N);
   let proper=[...classMap.values()].filter(z=>sum(z.u)<g);if(proper.length>20)throw Error("test unexpectedly large");
   let aInt=0n;
   for(let mask=0;mask<2**proper.length;mask++){
    let term=one;
    for(let j=0;j<proper.length;j++)term=mul(term,mask>>j&1?proper[j].p:complement(proper[j].p));
    for(let e of eligible)if(proper.every((z,j)=>!le(z.u,e)||(mask>>j&1))){
     let z=classMap.get(key(e));term=mul(term,complement(z?z.p:one));
    }
    let n=term.a.length-1;maxTermDegree=Math.max(maxTermDegree,n);if(n<N)strictReduction++;
    aInt+=integral(term,N);termChecks++;
   }
   let brute=0n;
   for(let mask=0;mask<2**eligible.length;mask++){
    let term=one,sgn=1n;
    for(let j=0;j<eligible.length;j++)if(mask>>j&1)sgn=-sgn;
    for(let z of competitors)if(eligible.some((e,j)=>(mask>>j&1)&&le(z.u,e)))term=mul(term,z.p);
    brute+=sgn*integral(term,N);ieTerms++;
   }
   let den=D**BigInt(N)*fac[N+1];
   if(aInt!==brute||aInt<0n||aInt>den)throw Error("exact mismatch "+[q,r,g,a,selected]);
   tests++;
   if(q===3&&r===3&&g===2&&key(a)==="1,1,1")examples.push({selected,num:String(aInt),den:String(den),competitors:N});
  }
 }
 return {tests,termChecks,ieTerms,strictReduction,zeroEligibility,maxN,maxTermDegree,examples};
}
console.log(JSON.stringify(checks(),null,2));
```

## Executed receipt

```json
{
  "tests": 736,
  "termChecks": 9344,
  "ieTerms": 130256,
  "strictReduction": 9246,
  "zeroEligibility": 86,
  "maxN": 30,
  "maxTermDegree": 10,
  "examples": [
    {
      "selected": true,
      "num": "5726700000000",
      "den": "7087500000000",
      "competitors": 9
    },
    {
      "selected": false,
      "num": "1",
      "den": "1",
      "competitors": 0
    }
  ]
}
```
