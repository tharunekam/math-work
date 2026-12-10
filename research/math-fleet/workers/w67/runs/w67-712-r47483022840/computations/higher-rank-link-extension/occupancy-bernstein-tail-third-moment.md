# Sharp third-moment Bernstein tail quadratures

W67 disjoint repeated-fibre lower construction; root IN_PROGRESS. Extend occupancy-bernstein-tail-second-moment.md (591e939cbe24b2ec53fd701957a2a38a075ca269). This is a theorem about relaxed nonnegative tails, not an extremal hypergraph optimality theorem. No numerical density gain credited yet.

Let e_h >= 0 on integers 1..D, with raw moments m_j = sum e_h h^j for j=0,1,2,3. Let F(h)=integral K(t) (1-t)^L [1-(1-t)^h] dt, for any integrable nonnegative weight K and integer L>=0. The exact weighted tail correction is bracketed sharply (among measures with these four moments) by two nonnegative measures on at most four integer nodes. These measures depend only on the moments, not on K or L. For D<=4 use the exact distribution recovered by interpolation. Zero mass is trivial.

## Lower rule

For D>=5 set S=sum e_h (h-1)(D-h)=-m_2+(D+1)m_1-Dm_0 and U=sum h e_h (h-1)(D-h)=-m_3+(D+1)m_2-Dm_1. If S=0 the measure is supported at 1,D, whose masses follow from m_0,m_1. Otherwise a=min(floor(U/S),D-2) lies in [2,D-2], and R=U-aS lies in [0,S]. Choose nodes N={1,a,a+1,D}. Their masses are lambda_n=sum e_h ell_n(h), where ell_n(h)=product_{v in N minus n}(h-v)/(n-v) is the cubic Lagrange basis. This uses only m_0..m_3. By polynomial interpolation all four moments match. The interior masses are (S-R)/[(a-1)(D-a)] and R/[a(D-a-1)], nonnegative. The endpoint masses are nonnegative because (h-a)(h-a-1)>=0 for integers h, and the remaining factor and denominator in each endpoint Lagrange basis have the same sign. 

For 0<w<1, f(h)=1-w^h has strictly negative fourth derivative. Cubic interpolation at N gives f(h)-p(h) = f^(4)(xi)/4! times (h-1)(h-a)(h-a-1)(h-D), which is nonnegative at every integer h in [1,D] (zero at nodes). At w=0 or 1, f is constant on these integers. Multiply by K(t)w^L and integrate to get sum lambda_n F(n) <= sum e_h F(h). Equality for the admissible quadrature measure itself proves sharpness.

## Upper rule

Search all disjoint adjacent pairs N={a,a+1,b,b+1}, 1<=a<a+1<b<b+1<=D. Compute the same cubic Lagrange masses from the four moments, and choose any pair with all masses nonnegative. Such a pair always exists:

The set of feasible nonnegative measures is compact (fixed total mass). Maximize the linear functional sum e_h (1-2^(-h)) over it. If a maximizing support contains x<z<v with z-x>=2 and v-z>=2, choose intervening integers y,u so x<y<z<u<v. For the five nodes s_i, define c_i=1/product_{j!=i}(s_i-s_j). The signs are +,-,+,-,+; the first four moment sums of c vanish by Lagrange interpolation of degrees 0..3 (leading degree-four coefficient). The weighted sum against 1-2^(-h) is its strictly negative fourth divided difference. Subtracting a sufficiently small positive multiple of c preserves nonnegativity, because only x,z,v lose mass, and strictly increases the objective. Contradiction. Thus the support has no such triple. Greedily cover its smallest node and its successor by one adjacent pair, then its smallest uncovered node and its successor by a second pair; a remaining node would give a forbidden triple. If the second smallest uncovered node is D, use {D-1,D}; if this overlaps the first pair (first starts at D-2), use {D-3,D-2} and {D-1,D}. If a single pair covers the support, extend to two disjoint adjacent pairs: use a pair on either side if space permits, otherwise the support is the central two nodes of D=4 and split into {1,2},{3,4}; for a singleton at D use {D-1,D} and {D-3,D-2}. This proves existence of a feasible two-pair support. For any such N, its cubic interpolation product is nonnegative at integer arguments (product of two adjacent-gap factors). The negative fourth derivative gives f(h)<=p(h). Integration proves the upper inequality simultaneously for all K,L. Equality on this feasible measure proves sharpness.

Thus the third-moment interval nests inside the sharp second-moment interval, since the feasible class is smaller. Lower rule O(1) after moments are supplied; upper rule O(D^2) candidates with O(1) arithmetic per candidate via cubic moment evaluations. The regression below deliberately computes masses directly from original coefficients instead. Product telescoping transfers these bounds to the earlier capped conditional factors at every k>r>2. The third shifted moment uses G'''(1)+(3-3L)G''(1)+(1-3L+3L^2)G'(1)-L^3G(1), minus the retained j<=L terms (j-L)^3 e_j. Derivatives are with respect to w and can be propagated by the product rule, without full coefficient expansion.

## Exact regression

All nonzero lists of lengths 1..8 over {0,1,2}; four beta weights, factorial scale 32!, exact BigInt rational comparisons. Verify both four-moment rules and nesting against both second-moment rules. No Lean verdict for the cubic theorem, no direct density improvement.

```js
function replay(){
const f=[1n];for(let i=1;i<=32;i++)f.push(f.at(-1)*BigInt(i));
const sum=xs=>xs.reduce((s,x)=>s+x,0n);
const add=(a,b)=>[a[0]*b[1]+b[0]*a[1],a[1]*b[1]];
const le=(a,b)=>a[0]*b[1]<=b[0]*a[1],eq=(a,b)=>le(a,b)&&le(b,a);
const mom=(e,j)=>sum(e.map((x,i)=>x*BigInt(i+1)**BigInt(j)));
function massAt(e,nodes,n){let num=0n,den=1n;for(let v of nodes)if(v!==n)den*=BigInt(n-v);
for(let h=1;h<=e.length;h++){let p=e[h-1];for(let v of nodes)if(v!==n)p*=BigInt(h-v);num+=p;}
return den<0n?[-num,-den]:[num,den];}
function rule(e,order,upper=false){
 const D=e.length,T=mom(e,0);if(D<=order+1)return e.map((x,i)=>[i+1,[x,1n]]);
 if(upper&&order===3){for(let a=1;a<=D-3;a++)for(let b=a+2;b<=D-1;b++){let nodes=[a,a+1,b,b+1].map(n=>[n,massAt(e,[a,a+1,b,b+1],n)]);if(nodes.every(([h,[n,d]])=>n>=0n&&d>0n))return nodes;}throw Error("no adjacent pairs");}
 let S=0n,U=0n;
 for(let h=1;h<=D;h++){let w=e[h-1]*BigInt(upper?D-h:h-1)*(order===3?BigInt(D-h):1n);S+=w;U+=BigInt(h)*w;}
 if(!S)return order===3?[[1,[e[0],1n]],[D,[e[D-1],1n]]]:[[upper?D:1,[T,1n]]];
 let a=Math.min(Number(U/S),D-(order===3||upper?2:1));
 let nodes=order===3?[1,a,a+1,D]:[upper?D:1,a,a+1];
 return nodes.map(n=>[n,massAt(e,nodes,n)]);
}
let tails=0,weighted=0,strictLower=0,strictUpper=0,exactLower=0,exactUpper=0,degenerateLower=0;
function check(e){if(!mom(e,0))return;let D=e.length;
 const low=rule(e,3),high=rule(e,3,true),prev=rule(e,2),prevHigh=rule(e,2,true);
 if(low.length<4)degenerateLower++;
 for(let ns of [low,high]){for(let [h,[n,d]] of ns)if(h<1||h>D||n<0n||d<=0n)throw Error("invalid mass");
 for(let j=0;j<=3;j++){let actual=ns.reduce((s,[h,v])=>add(s,[v[0]*BigInt(h)**BigInt(j),v[1]]),[0n,1n]);if(!eq(actual,[mom(e,j),1n]))throw Error("moment");}}
 for(let [L,a,b] of [[1,0,0],[2,1,2],[3,2,1],[1,0,3]]){let J=h=>f[32]*f[L+a+h]*f[b]/f[L+a+h+b+1],F=h=>J(0)-J(h);
 let ev=ns=>ns.reduce((s,[h,v])=>add(s,[v[0]*F(h),v[1]]),[0n,1n]);
 let x=ev(prev),y=ev(low),z=[sum(e.map((v,i)=>v*F(i+1))),1n],u=ev(high),v=ev(prevHigh);
 if(!le(x,y)||!le(y,z)||!le(z,u)||!le(u,v))throw Error("envelope");
 if(!eq(x,y))strictLower++;if(!eq(u,v))strictUpper++;if(eq(y,z))exactLower++;if(eq(u,z))exactUpper++;weighted++;
 }tails++;}
function go(e,n){if(!n){check(e);return;}for(let i=0n;i<=2n;i++)go([...e,i],n-1);}
for(let D=1;D<=8;D++)go([],D);
return {tails,weighted,strictLower,strictUpper,exactLower,exactUpper,degenerateLower};}
console.log(JSON.stringify(replay(),null,2));
```

```json
{
  "tails": 9832,
  "weighted": 39328,
  "strictLower": 37584,
  "strictUpper": 37584,
  "exactLower": 3904,
  "exactUpper": 6784,
  "degenerateLower": 68
}
```
