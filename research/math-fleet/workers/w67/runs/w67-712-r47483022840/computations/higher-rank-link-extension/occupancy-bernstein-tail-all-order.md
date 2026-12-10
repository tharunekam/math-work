# All-order discrete moment quadrature for repeated-fibre Bernstein tails

W67 lower strand, root IN_PROGRESS. Generalizes the third-moment result at 5e8e02ac29b60a8278df90fe9ac731a4961a406a. This is a self-contained finite-grid quadrature argument, not a novelty claim about classical moment theory or a solved density theorem.

Let e_h>=0 on 1,...,D. Fix moments of degrees 0,...,n-1, 1<=n<=D. For every nonnegative integrable K and L>=0, let F(h)=integral K(t)(1-t)^L[1-(1-t)^h] dt. There exist two nonnegative n-node quadratures (zero masses permitted) depending only on the moments, simultaneously minimizing and maximizing sum e_h F(h) over the relaxed moment class.

For a sorted n-node set N, P_N(h)=product_{v in N}(h-v). The lower rule has (-1)^(n+1) P_N(h)>=0 at all grid points; the upper rule has the reverse inequality. For odd n the lower support consists of endpoint 1 and adjacent pairs, and the upper consists of adjacent pairs and endpoint D. For even n the lower consists of both endpoints and adjacent pairs, the upper of adjacent pairs alone. These descriptions include zero masses and n=D. When n=D both are exact.

Proof: first take a generic feasible moment vector not in any span of fewer than n distinct moment columns (1,h,...,h^(n-1)). The fixed-mass feasible polytope is compact, and its extreme points have at most n positive masses: otherwise a nonzero null vector on the support permits a small two-sided perturbation. Genericity forces exactly n positive masses. Minimize (or maximize) the test functional f(h)=1-2^(-h) at an extreme point. Let p be its degree <=n-1 interpolant on the support. For any h outside the support, add epsilon mass at h and subtract epsilon times the Lagrange weights of h at the support nodes. All n moments remain unchanged and sufficiently small epsilon>0 preserves nonnegativity because all original support masses are positive. Optimality implies f(h)-p(h)>=0 for minimization, <=0 for maximization. The nth derivative of f has strict sign (-1)^(n+1), hence the interpolation remainder forces exactly the stated grid sign of P_N.

The alternating signs between roots show that any interval of forbidden sign must have no integer strictly inside, hence adjacent roots; forbidden exterior signs force the corresponding endpoint. This yields the listed patterns. Conversely any such pattern has the requisite sign. For general moments, approximate the original e by strictly positive coefficient vectors whose moment vectors avoid the finitely many proper spans (the moment map has full row rank by Vandermonde, hence images of positive open sets have interior). Take a sequence converging to e; select a subsequence with constant lower support, and separately one with constant upper support, using finiteness of the grid. Lagrange masses depend linearly on the moments, so their limits are nonnegative and exactly preserve the original moments. Zero total mass is trivial.

For every w in (0,1), h->1-w^h has nth derivative of the same sign. Its interpolation remainder has the same required sign on the grid. At w=0 or 1 the function is constant on the positive integers. Multiply the pointwise inequalities by K(t)(1-t)^L and integrate. Sharpness follows because each quadrature measure is itself feasible. Nesting with n follows directly by shrinking the feasible moment class. This gives exact rational lower/upper certificates for any rational beta-polynomial weight, with exactness at n=D, no numerical root finding. Enumerate only endpoint/adjacent-pair patterns, compute Lagrange masses from moments, and accept the first nonnegative rule. For fixed n there are at most O(D^floor(n/2)) patterns; computing moments via truncated product derivatives avoids full coefficient expansion. This extends the earlier capped-product lower certificates by telescoping; no new numerical density bound or Lean verdict claimed here.

## Exact regression

Exhaustive nonzero lists of lengths 1..7 over {0,1,2}, every n from 1 to D, three beta weights. All arithmetic BigInt. The replay enumerates all node sets then filters by the grid sign (not the optimized pattern enumeration).
```js
const replay=()=>{
 const sum=a=>a.reduce((s,x)=>s+x,0n), fac=[1n];for(let j=1;j<=32;j++)fac.push(fac.at(-1)*BigInt(j));
 function comb(D,n,start=1,p=[]){if(n===0)return [p];let a=[];for(let h=start;h<=D-n+1;h++)a.push(...comb(D,n-1,h+1,[...p,h]));return a;}
 function prod(N,h){return N.reduce((s,v)=>s*BigInt(h-v),1n)}
 const cache=new Map();
 function rules(D,n,lower){const key=[D,n,lower].join();if(cache.has(key))return cache.get(key);const a=comb(D,n).filter(N=>Array.from({length:D},(_,i)=>prod(N,i+1)).every(v=> (lower?1n:-1n)*(n%2?1n:-1n)*v>=0n)).map(N=>({N,rows:N.map(v=>{let O=N.filter(x=>x!==v),d=prod(O,v);return {den:d<0n?-d:d,coeff:Array.from({length:D},(_,i)=>(d<0n?-1n:1n)*prod(O,i+1))}})}));cache.set(key,a);return a}
 function rule(e,n,lower){let D=e.length;for(let {N,rows} of rules(D,n,lower)){let m=rows.map(({den,coeff})=>[sum(e.map((x,i)=>x*coeff[i])),den]);if(m.every(([x])=>x>=0n)){let d=m.reduce((s,v)=>s*v[1],1n),a=m.map(([x,y])=>x*(d/y));for(let j=0;j<n;j++){if(sum(a.map((x,i)=>x*BigInt(N[i])**BigInt(j)))!==d*sum(e.map((x,i)=>x*BigInt(i+1)**BigInt(j))))throw Error("moment");}return {N,a,d}}}throw Error("no rule")}
 let tails=0, rulesFound=0, moments=0, inequalities=0, strictLower=0,strictUpper=0, exactAtFull=0;
 function check(e){if(!sum(e))return;let D=e.length;tails++;let prev;for(let n=1;n<=D;n++){let lo=rule(e,n,true),hi=rule(e,n,false);rulesFound+=2;moments+=2*n;let vals=[];for(let [L,a,b] of [[0,0,0],[1,1,2],[3,0,3]]){let J=h=>fac[32]*fac[L+a+h]*fac[b]/fac[L+a+h+b+1],F=h=>J(0)-J(h);let exact=sum(e.map((x,i)=>x*F(i+1))),ev=r=>[sum(r.a.map((x,i)=>x*F(r.N[i]))),r.d],l=ev(lo),u=ev(hi);if(l[0]>exact*l[1]||u[0]<exact*u[1])throw Error("envelope");inequalities+=2;if(prev){let [pl,pu]=prev[vals.length];if(pl[0]*l[1]>l[0]*pl[1]||u[0]*pu[1]>pu[0]*u[1])throw Error("nest");inequalities+=2;if(pl[0]*l[1]<l[0]*pl[1])strictLower++;if(u[0]*pu[1]<pu[0]*u[1])strictUpper++}if(n===D){if(l[0]!==exact*l[1]||u[0]!==exact*u[1])throw Error("full");exactAtFull++}vals.push([l,u])}prev=vals}}
 function go(e,D){if(!D){check(e);return;}for(let i=0n;i<=2n;i++)go([...e,i],D-1)}for(let D=1;D<=7;D++)go([],D);
 return {tails,rulesFound,moments,inequalities,strictLower,strictUpper,exactAtFull};
};
console.log(JSON.stringify(replay(),null,2));
```
```json
{
  "tails": 3272,
  "rulesFound": 42592,
  "moments": 162216,
  "inequalities": 235920,
  "strictLower": 42552,
  "strictUpper": 40554,
  "exactAtFull": 9816
}
```
