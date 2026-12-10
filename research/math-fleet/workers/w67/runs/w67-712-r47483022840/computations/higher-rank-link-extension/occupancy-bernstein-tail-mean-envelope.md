# All-rank mean-constrained Bernstein tail corrections

Disjoint W67 repeated-fibre lower construction; root IN_PROGRESS. Extends occupancy-bernstein-error-envelope.md (6e03b0f5ce87a28b65fff0708ded4e02d6c8c926). Gives a stronger integrated lower certificate for the conditional integral and a tighter upper error estimate without increasing the degree of any product. No numerical extremal-density gain or Lean verification of this new theorem is claimed here.

Let w=1-t, 0<=t<=1, G=sum_{j=0}^m e_j w^j, e_j>=0, sum e_j<=1, H=1-G. Let P_L and Q_L be the prior lower and upper caps. Let D=m-L, T=sum_{h=1}^D e_{L+h}, M=sum_{h=1}^D h e_{L+h}. If T=0 the tail gap vanishes. Otherwise 1<=M/T<=D.

For any nonnegative integrable weight K define J(a,b)=int K*w^a*t^b and F(h)=J(L,0)-J(L+h,0). The exact weighted gap is sum_{h=1}^D e_{L+h} F(h). The increments F(h+1)-F(h)=J(L+h,1) are nonnegative and nonincreasing; hence the piecewise-linear interpolant of F on [0,D] is increasing and concave. In particular F(0)=0, F(h)<=F(D) and F(h)<=h F(1).

For D>=2, the chord between 1 and D gives the lower bound
    A(K) = ((D*T-M)*F(1)+(M-T)*F(D))/(D-1).
For the upper bound, let a=floor(M/T), R=M-a*T. Discrete concavity and Jensen's inequality give
    B(K) = (T-R)*F(a)+R*F(a+1).
When R=0 use just T*F(a), so no evaluation beyond D is needed. When D=1 both estimates are T*F(1); when T=0 both are zero. The same inequalities hold pointwise, taking F(h)=w^L*(1-w^h). Integration does not change the weights.

Consequently
    T*F(1) <= A(K) <= int K*(H-P_L) <= B(K)
         <= min(T*F(D), M*F(1)).
The first inequality follows from F(D)>=F(1). The last follows because the interpolant is bounded above both by F(D) and by the line h F(1). These are the sharp bounds over all nonnegative tail coefficient distributions on {1,...,D} with only T and M fixed: the lower is attained by the endpoint-supported measure, the upper by the adjacent-integer measure. This is a statement about the relaxed moment class, not necessarily about which tails arise from a primitive product. A(K) is at least the gain from raising this one factor's cap by one, with strict gain when K has positive interior mass, D>1 and M>T. If D=0 the tail is empty.

For a product of blocking factors H_i with caps P_i,Q_i, telescope:
    prod H_i - prod P_i = sum_i (H_i-P_i) prod_{j<i}P_j prod_{j>i}H_j.
For any nonnegative common weight K, set K_i^- = K prod_{j!=i}P_j, K_i^+ = K prod_{j<i}P_j prod_{j>i}Q_j. The exact conditional integral is enclosed by
    int K prod P_i + sum_i A_i(K_i^-) <= int K prod H_i
      <= int K prod P_i + sum_i B_i(K_i^+).
The lower estimate credits all single-factor tail corrections simultaneously without double counting; all other nonnegative product cross terms can be discarded. The upper improves or equals the preceding error-envelope certificate for the same ordering. Each K_i uses the capped polynomial degree; F only needs beta moments at up to four exponents. No high-degree convolution is required. Any lower certificate for an individual conditional summand can be added with its nonnegative weight in the all-rank repeated-fibre selected/absent formula. This produces a rigorous stronger lower-construction integral certificate, not an extremal upper bound. For fixed construction data, one may choose the maximum of this and other valid lower certificates.

## Exact replay

The regression uses scaled integer primitive endpoint pairs 0<=b<=a<=2, scale 2 per primitive, all lists of lengths 1..5, all cap levels, three nonnegative test weights, and 12,000 deterministic three-factor products. Full-degree complement is evaluated independently of the cap and compared by exact beta fractions. No rounding is used. In the replay the function text is JSON-free except output; run with Node.js.

```js
const bin=(n,k)=>{if(k<0||k>n)return 0n;let r=1n;for(let j=1;j<=k;j++)r=r*BigInt(n-j+1)/BigInt(j);return r};
const mul=(a,b)=>{let c=Array(a.length+b.length-1).fill(0n);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)c[i+j]+=a[i]*b[j];return c};
const fac=[1n];for(let n=1;n<=40;n++)fac.push(fac[n-1]*BigInt(n));
const I=(a,w=0,t=0)=>{let d=a.length-1;return [a.reduce((s,v,i)=>s+v*fac[i+t]*fac[d-i+w],0n),fac[d+w+t+1]]};
const add=(a,b)=>[a[0]*b[1]+b[0]*a[1],a[1]*b[1]],sub=(a,b)=>[a[0]*b[1]-b[0]*a[1],a[1]*b[1]],scale=(a,c)=>[a[0]*c,a[1]],div=(a,c)=>[a[0],a[1]*c],le=(a,b)=>a[0]*b[1]<=b[0]*a[1],lt=(a,b)=>le(a,b)&&!le(b,a),min=(a,b)=>le(a,b)?a:b;
const opts=[];for(let a=0n;a<=2n;a++)for(let b=0n;b<=a;b++)opts.push([a,b]);
function cap(F,L){let n=F.length,e=F.reduce((p,[a,b])=>mul(p,[b,a-b]),[1n]),D=2n**BigInt(n),T=e.slice(L+1).reduce((a,b)=>a+b,0n),M=e.slice(L+1).reduce((a,b,j)=>a+b*BigInt(j+1),0n);
 const lo=Array.from({length:L+1},(_,i)=>D*bin(L,i)-e.slice(0,L+1).reduce((s,x,j)=>s+x*bin(L-j,i),0n)-T*bin(0,i));
 const hi=lo.map((x,i)=>x+(i===0?T:0n));
 const exact=Array.from({length:n+1},(_,i)=>D*bin(n,i)-e.reduce((s,x,j)=>s+x*bin(n-j,i),0n));
 return {n,L,T,M,lo,hi,exact,D};}
function envelope(c,K){let {n,L,T,M}=c,H=n-L;const F=h=>sub(I(K,L),I(K,L+h));if(!T)return {lo:[0n,1n],hi:[0n,1n],old:[0n,1n],first:[0n,1n]};
 let a=Number(M/T),r=M%T,lo=H===1?scale(F(1),T):div(add(scale(F(1),BigInt(H)*T-M),scale(F(H),M-T)),BigInt(H-1));
 let hi=r===0n?scale(F(a),T):add(scale(F(a),T-r),scale(F(a+1),r));
 return {lo,hi,old:min(scale(F(H),T),scale(I(K,L,1),M)),first:scale(F(1),T)};}
let factors=0,levels=0,weighted=0,strictLower=0,strictOverNext=0,strictUpper=0,products=0,strictProductLower=0,strictProductUpper=0;let roster=[];
function check(F){for(let L=1;L<=F.length;L++){let c=cap(F,L),{lo,exact,n}=c;for(const K of [[1n],[1n,2n,1n],[0n,1n,3n]]){let gap=sub(I(mul(exact,K)),I(mul(lo,K))),v=envelope(c,K);if(!le(v.first,v.lo)||!le(v.lo,gap)||!le(gap,v.hi)||!le(v.hi,v.old))throw Error("moment enclosure");if(lt([0n,1n],v.lo))strictLower++;if(lt(v.first,v.lo))strictOverNext++;if(lt(v.hi,v.old))strictUpper++;weighted++}if(n<=3)roster.push(c);levels++}factors++}
function go(F,n){if(!n){check(F);return}for(const o of opts)go([...F,o],n-1)}
for(let n=1;n<=5;n++)go([],n);
for(let i=0;i<12000;i++){const cs=[roster[i%roster.length],roster[(i*37+17)%roster.length],roster[(i*113+51)%roster.length]],K=[1n,2n];let low=cs.reduce((p,c)=>mul(p,c.lo),K),exact=cs.reduce((p,c)=>mul(p,c.exact),K);
let lo=[0n,1n],hi=[0n,1n],old=[0n,1n];for(let j=0;j<cs.length;j++){let kl=cs.reduce((p,c,k)=>k===j?p:mul(p,c.lo),K),ku=cs.reduce((p,c,k)=>k===j?p:mul(p,k<j?c.lo:c.hi),K);lo=add(lo,envelope(cs[j],kl).lo);let v=envelope(cs[j],ku);hi=add(hi,v.hi);old=add(old,v.old)}
let gap=sub(I(exact),I(low));if(!le(lo,gap)||!le(gap,hi)||!le(hi,old))throw Error("product enclosure");if(lt([0n,1n],lo))strictProductLower++;if(lt(hi,old))strictProductUpper++;products++}
console.log(JSON.stringify({factors,levels,weighted,strictLower,strictOverNext,strictUpper,products,strictProductLower,strictProductUpper},null,2));
```

## Executed receipt

```json
{
  "factors": 9330,
  "levels": 44790,
  "weighted": 134370,
  "strictLower": 21870,
  "strictOverNext": 11502,
  "strictUpper": 11094,
  "products": 12000,
  "strictProductLower": 4893,
  "strictProductUpper": 936
}
```

Executed with the same exact arithmetic and output object (host text output instead of console.log). Full root remains open. Foreground upper work untouched.
