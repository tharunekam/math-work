# Sharp second-moment Bernstein tail bounds (all ranks)

Disjoint W67 repeated-fibre lower strand. Root IN_PROGRESS. Extends occupancy-bernstein-tail-mean-envelope.md at a902d8f117f5189247abf3dc04e41d5d12ec38f1. This is an exact mathematical integration certificate, not a new numerical density bound or native Lean proof.

Let e_h>=0, h=1,...,D, be omitted coefficients after cap L, with mass T, first moment M and second raw moment V. For nonnegative integrable K put F(h)=int K(t) (1-t)^L [1-(1-t)^h] dt. The target correction is sum e_h F(h). We construct two measures with these same three moments, each supported on at most three integers. If T=0, the gap is zero. If D<=2 the original measure is determined. Assume D>=3.

Lower measure: anchor 1. Set S=M-T, U=V-M. If S=0 all mass is at 1. Otherwise 2<=U/S<=D. Put a=min(floor(U/S),D-1), R=U-aS. Use masses x=(S-R)/(a-1) at a, y=R/a at a+1, z=T-x-y at 1.

Upper measure: anchor D. Set S=DT-M, U=DM-V. If S=0 all mass is at D. Otherwise 1<=U/S<=D-1. Put a=min(floor(U/S),D-2), R=U-aS. Use masses x=(S-R)/(D-a) at a, y=R/(D-a-1) at a+1, z=T-x-y at D.

In each case 0<=R<=S, x,y>=0 and the moment equalities follow from the two anchor-weighted equations (sum (h-anchor)e_h and sum h(h-anchor)e_h) plus total mass. To prove z>=0, use the integer inequality (h-a)(h-a-1)>=0 on the entire support. The original measure and the three-node candidate have the same quadratic moment, so z(anchor-a)(anchor-a-1)=sum e_h(h-a)(h-a-1)>=0. The anchor factor is strictly positive.

For 0<w<1, f(h)=1-w^h has positive third derivative -w^h(log w)^3. Quadratic interpolation at the lower nodes 1,a,a+1 has remainder f'''(xi)(h-1)(h-a)(h-a-1)/6>=0 for integer h in [1,D]; at the upper nodes a,a+1,D the remainder is <=0. At w=0 or 1 the function is constant on the positive integer domain, so the result persists there. Multiply by K(t)w^L and integrate. Quadratic expectations agree by the three moments. Thus
  sum lower_mass F(node) <= sum e_h F(h) <= sum upper_mass F(node).
The bounds are sharp over the relaxed moment class, since the two extremizing measures are admissible. They dominate the prior first-moment lower and upper envelopes by nesting of feasible moment classes. For a product of capped factors the earlier telescoping argument applies unchanged: use all-lower companion factors for the lower corrections and mixed lower/upper companions for the upper ones. These need at most six F evaluations per factor (three per side); no degree expansion of the product. This transfers to the all-rank conditional selected/absent formula under its existing nonnegative weight hypotheses. No claim of sharpness over actual primitive-product tails or over extremal hypergraphs.

Second moments need no full coefficient expansion: for nonblocking G(w), use V=G''(1)+(1-2L)G'(1)+L^2G(1)-sum_{j<=L}(j-L)^2 e_j. Here derivatives refer to w. For a product, propagate its value, first derivative and second derivative at w=1 by the product rule, then subtract the retained terms. T and M are obtained similarly. This adds constant arithmetic per primitive in addition to the existing cap construction.

## Exact replay
All nonzero coefficient lists of lengths 1..8 with coefficients 0,1,2; four beta-monomial weights. Integrals are scaled by 32! (all denominators divide this), and comparisons use integer fractions. Independently checks all three moments, nonnegative support weights, and nesting with first-moment bounds. No rounding.

```js
function replay(){
 const fac=[1n];for(let i=1;i<=32;i++)fac.push(fac.at(-1)*BigInt(i));
 const sum=(xs)=>xs.reduce((a,b)=>a+b,0n);
 const le=(a,b)=>a[0]*b[1]<=b[0]*a[1],eq=(a,b)=>le(a,b)&&le(b,a);
 const add=(a,b)=>[a[0]*b[1]+b[0]*a[1],a[1]*b[1]];
 function moment(e,anchor){
  const D=e.length,T=sum(e),M=sum(e.map((x,i)=>x*BigInt(i+1))),V=sum(e.map((x,i)=>x*BigInt((i+1)**2)));
  if(!T)return [];
  if(D<=2)return e.map((x,i)=>[i+1,[x,1n]]);
  const lower=anchor===1,S=lower?M-T:BigInt(D)*T-M,U=lower?V-M:BigInt(D)*M-V;
  if(!S)return [[anchor,[T,1n]]];
  let a=Number(U/S); if(lower)a=Math.min(a,D-1);else a=Math.min(a,D-2);
  const R=U-BigInt(a)*S;
  const x=[S-R,BigInt(Math.abs(a-anchor))],y=[R,BigInt(Math.abs(a+1-anchor))];
  const s=add(x,y),z=[T*s[1]-s[0],s[1]];
  const nodes=[[anchor,z],[a,x],[a+1,y]];
  if(nodes.some(([h,v])=>h<1||h>D||v[0]<0n||v[1]<=0n))throw Error("nonnegative weights");
  for(let j=0;j<=2;j++){const actual=nodes.reduce((s,[h,v])=>add(s,[v[0]*BigInt(h)**BigInt(j),v[1]]),[0n,1n]);if(!eq(actual,[sum(e.map((x,i)=>x*BigInt(i+1)**BigInt(j))),1n]))throw Error("moment");}
  return nodes;
 }
 let tails=0,weighted=0,strictLower=0,strictUpper=0,exactLower=0,exactUpper=0;
 function check(e){const D=e.length,T=sum(e),M=sum(e.map((x,i)=>x*BigInt(i+1)));if(!T)return;
 const low=moment(e,1),high=moment(e,D);
 for(const [L,a,b] of [[1,0,0],[2,1,2],[3,2,1],[1,0,3]]){
  const J=h=>fac[32]*fac[L+a+h]*fac[b]/fac[L+a+h+b+1];const F=h=>J(0)-J(h);
  const exact=[sum(e.map((x,i)=>x*F(i+1))),1n];
  const evalNodes=ns=>ns.reduce((s,[h,v])=>add(s,[v[0]*F(h),v[1]]),[0n,1n]);
  const A=D===1?exact:[(BigInt(D)*T-M)*F(1)+(M-T)*F(D),BigInt(D-1)];
  const q=Number(M/T),R=M%T,B=[(T-R)*F(q)+(R?R*F(q+1):0n),1n];
  const C=evalNodes(low),E=evalNodes(high);
  if(!le(A,C)||!le(C,exact)||!le(exact,E)||!le(E,B))throw Error("envelope");
  if(!eq(A,C))strictLower++;if(!eq(E,B))strictUpper++;if(eq(C,exact))exactLower++;if(eq(E,exact))exactUpper++;weighted++;
 } tails++}
 function go(e,n){if(!n){check(e);return;}for(let i=0n;i<=2n;i++)go([...e,i],n-1)}
 for(let D=1;D<=8;D++)go([],D);
 return {tails,weighted,strictLower,strictUpper,exactLower,exactUpper};
}
console.log(JSON.stringify(replay(),null,2));
```

## Executed receipt
```json
{
  "tails": 9832,
  "weighted": 39328,
  "strictLower": 39096,
  "strictUpper": 38592,
  "exactLower": 1744,
  "exactUpper": 1744
}
```
