# All-rank degree-capped positive Bernstein certificates for blocking complements

Disjoint W67 repeated-fibre lower construction, following occupancy-concave-chord-compression.md and occupancy-positive-bernstein-convolution.md. This is a new finite-degree hierarchy for the conditional probability summands, not a claim of a new numerical density bound or a root proof.

Fix a priority interval and its normalized coordinate t in [0,1], w=1-t. A class nonblocking factor G is a product of m nonincreasing affine probabilities, say G(t)=prod_i (b_i + (a_i-b_i)w), with 0<=b_i<=a_i<=1. This includes both selected and absent cases in the existing exact excess-class formula. Constant factors are allowed. Write G(t)=sum_{j=0}^m e_j w^j, where all e_j>=0, A=sum e_j=G(0)<=1, B=e_0=G(1). For any integer 1<=L<=m, define the tail T_L=A-sum_{j<L}e_j and the capped blocking factor

    H_L(t) = (1-A) + sum_{j=1}^{L-1} e_j (1-w^j) + T_L (1-w^L).

Then H_1(t)=(1-t)(1-A)+t(1-B) is the endpoint chord, H_m(t)=1-G(t) exactly, and
    0 <= H_1 <= H_2 <= ... <= H_m <= 1.
Indeed for L<m, H_{L+1}-H_L = T_{L+1} w^L t >=0. All H_L have the exact original endpoint values. If m=0 the factor is identically zero for the empty product, and any constant blocking factor can simply be extracted. At L=2 the extra improvement over the chord is exactly T_2 t(1-t); it is strictly positive in the open interval iff at least two primitive factors have strictly positive slopes in w and the remaining factors permit a nonzero higher coefficient. For example G=w^2 gives H_1=t, H_2=2t-t^2 and integrated blocking improves from 1/2 to 2/3.

**Positive Bernstein coefficients.** In the raw basis t^i w^{L-i}, i=0,...,L, put d_j=e_j for j<L and d_L=T_L. The coefficient vector is
    C_i = (1-A) binom(L,i) + sum_{j=1}^L d_j [binom(L,i)-binom(L-j,i)].
Here binom(n,i)=0 if i>n. This follows by expanding (t+w)^L=1 and w^j(t+w)^{L-j}. Every C_i is nonnegative and at most binom(L,i). Degree elevation from L to L+1 is ordinary convolution by (1,1); its difference from the new vector has nonnegative coefficients because H_{L+1}-H_L=T_{L+1} w^L t. Consequently pointwise and coefficientwise hierarchy survives multiplication by all other nonnegative Bernstein factors of the conditional summand (degree-elevate to a common degree if needed). Integration is the earlier exact beta rule. Thus replacing any blocking complements by independent caps gives a rigorous rational integrated lower certificate at every k>r>2, at degree bounded by the sum of chosen caps plus the nonblocking primitive degrees. It dominates the preceding product of chords before any compression when the same endpoint factors are used, and is exact in blocking factors when all caps reach their primitive counts. It can be combined with previously certified bounds by taking their maximum. No optimization of the caps or numerical density gain is asserted here.

**Computational complexity and exact arithmetic.** A and the first L coefficients of prod(b_i+(a_i-b_i)w) require only O(mL) arithmetic operations by truncated multiplication (O(L) storage); T_L=A-sum_{j<L}e_j. Repeated primitive factors can alternatively use truncated binomial expansions. For safe rational arithmetic, use exact rational primitive endpoints. If rounding endpoints or coefficients, one must preserve the one-sided bound (e.g. round a_i,b_i upward before computing the blocking complement; independently floor final nonnegative Bernstein coefficients). Arbitrary independently rounded intermediate A and e_j do not automatically give a safe tail. This caveat matters for later large-q fixed-point use.

**Regression.** The following literal replay exhausts all ordered lists of 1..6 monotone primitive pairs (a_i,b_i) from {0,1/2,1}. It scales endpoints by 2 and probability polynomials by 2^m, so every coefficient computation is exact BigInt. It checks both endpoint values, coefficient bounds, coefficientwise degree elevation, exact terminal equality to the independently convolved complement, five rational evaluation points, and an integrated mixed-factor product against the full-degree result. The common extra factor (1,2) in the test is a scaled probability chord; common scale cancels in the comparison. These checks are algebra regressions, not kernel verification or a numerical lower-density replay.

```js
function replay(){
 const binom=(n,k)=>{if(k<0||k>n)return 0n;let r=1n;for(let i=1;i<=k;i++)r=r*BigInt(n-i+1)/BigInt(i);return r};
 const mul=(a,b)=>{let c=Array(a.length+b.length-1).fill(0n);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)c[i+j]+=a[i]*b[j];return c};
 const sum=a=>a.reduce((x,y)=>x+y,0n);
 const fac=[1n];for(let i=1;i<=16;i++)fac.push(fac[i-1]*BigInt(i));
 const int=a=>{let n=a.length-1;return [a.reduce((s,x,i)=>s+x*fac[i]*fac[n-i],0n),fac[n+1]]};
 const ge=(a,b)=>a[0]*b[1]>=b[0]*a[1];
 const opts=[];for(let a=0n;a<=2n;a++)for(let b=0n;b<=a;b++)opts.push([a,b]);
 function coeff(F,L){let c=[1n];for(const [a,b] of F)c=mul(c,[b,a-b]).slice(0,L);let A=F.reduce((x,[a])=>x*a,1n),D=2n**BigInt(F.length);let tail=A-sum(c);if(tail<0n)throw Error("tail");c.push(tail);
 return Array.from({length:L+1},(_,i)=>(D-A)*binom(L,i)+c.reduce((s,e,j)=>s+e*(binom(L,i)-binom(L-j,i)),0n));}
 let cases=0,levels=0,elevatedChecks=0,strictQuadratic=0,exactTerminal=0,pointChecks=0,mixedChecks=0;
 function check(F){let n=F.length,D=2n**BigInt(n),A=F.reduce((x,[a])=>x*a,1n),B=F.reduce((x,[a,b])=>x*b,1n);
 let direct=F.reduce((p,[a,b])=>mul(p,[a,b]),[1n]).map((v,i)=>D*binom(n,i)-v);
 let prior=null;
 for(let L=1;L<=n;L++){let c=coeff(F,L);if(c.some((v,i)=>v<0n||v>D*binom(L,i))||c[0]!==D-A||c[L]!==D-B)throw Error("bounds/endpoints");
 if(prior){let e=mul(prior,[1n,1n]);if(c.some((v,i)=>v<e[i]))throw Error("elevation");elevatedChecks+=c.length;if(L===2&&ge(int(c),int(e))&&!ge(int(e),int(c)))strictQuadratic++;}
 if(L===n){if(c.some((v,i)=>v!==direct[i]))throw Error("terminal");exactTerminal++}
 for(let u=0n;u<=4n;u++){const pow=(v,k)=>v**BigInt(k);let p=c.reduce((s,v,i)=>s+v*pow(u,i)*pow(4n-u,L-i),0n);let q=direct.reduce((s,v,i)=>s+v*pow(u,i)*pow(4n-u,n-i),0n);if(p*4n**BigInt(n-L)>q)throw Error("point");pointChecks++}
 const z=[1n,2n];if(!ge(int(mul(direct,z)),int(mul(c,z))))throw Error("mixed");mixedChecks++;
 prior=c;levels++}
 cases++}
 function go(F,n){if(!n){check(F);return}for(const o of opts)go([...F,o],n-1)}
 for(let n=1;n<=6;n++)go([],n);
 return {cases,levels,elevatedChecks,strictQuadratic,exactTerminal,pointChecks,mixedChecks};
}
console.log(JSON.stringify(replay(),null,2));
```

## Executed receipt

```json
{
  "cases": 55986,
  "levels": 324726,
  "elevatedChecks": 1323540,
  "strictQuadratic": 18441,
  "exactTerminal": 55986,
  "pointChecks": 1623630,
  "mixedChecks": 324726
}
```
