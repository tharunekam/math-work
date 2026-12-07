# Popular-difference spectrum under arbitrary partitions

Written proof and finite arithmetic audit, not Lean or stock acceptance. This extends PartitionDifferenceCapacity.md from support and pair counts to the entire upper-tail spectrum of same-color difference multiplicities. It does not settle the open modular child.

Let D be a nonempty subset of [1,n], m=|D|, and choose one k-term progression of step d for each d in D, k>=2, contained in A. Work on integers or modulo q>max(n,(k-1)n), so the terms within each progression are distinct and every index difference times d is represented uniquely as a positive integer h<=M=(k-1)n. Partition A into t>=1 parts. Let r(h) count ordered pairs (a,a+h) in A lying in the same part (cyclic addition in the modular case). Let c(h)=#{d in D : d divides h and 1<=h/d<k} and K=max_h c(h). All sums below run over 1<=h<=M.

For each d and 1<=j<k let v_d(j) count the pairs at lag j in the selected progression whose endpoints have the same color. Then v_d(j)<=min(k-j,r(jd)). If l_i counts that row's points of color i, summing v_d gives sum_i binom(l_i,2)>=k(k-t)/(2t) by Cauchy-Schwarz. Define

    L=max(0,ceil(k(k-t)/(2t))),
    B(u)=sum_{j=1}^{k-1} min(k-j,u-1)
        =(u-1)k-u(u-1)/2,
    E(u)=max(0,L-B(u)),

for 1<=u<k. Write z_+=max(z,0). Subtracting the truncated baseline yields

    sum_j (v_d(j)-u+1)_+ >= E(u).

Group these terms by h=jd, each group having c(h) possible contributors. Since every contributor is at most (r(h)-u+1)_+, this proves the weighted excess spectrum inequality

    sum_h c(h)(r(h)-u+1)_+ >= m E(u).                         (1)

A separate bound counts popular differences, avoiding an upper bound on the possibly large ambient r(h): each positive contributor is at most k-u and requires r(h)>=u. Hence

    (k-u) sum_{h:r(h)>=u} c(h) >= m E(u).                     (2)

In particular the number of h in [1,M] with c(h)>0 and r(h)>=u is at least m E(u)/(K(k-u)). All conclusions hold simultaneously for every partition and every threshold.

When t=1 the full row is monochromatic, so v_d(j)=k-j. The sharp row demands in (1) and (2) can be replaced respectively by binom(k-u+1,2) and k-u (after dividing out the factor k-u in (2)). This gives

    sum_h c(h)(r(h)-u+1)_+ >= m (k-u)(k-u+1)/2,
    sum_{h:r(h)>=u} c(h) >= m(k-u).

Thus one obtains the full popularity distribution, not just total pair mass or a single difference-support estimate. For prime directions d>=k, K=1: two distinct such primes dividing jd would force j>=k. For unrestricted directions, K<=max_{h<=M} tau(h).

## Consequence at the integer-power budget

Take k>=8t and u=floor(k/(4t)). Then u>=2, L>=7k^2/(16t), B(u)<=k^2/(4t), and E(u)>=3k^2/(16t). Hence every such partition has at least 3mk/(16Kt) distinct supported differences of same-color multiplicity at least floor(k/(4t)).

For a deficient modular configuration m>b|A|, the number of these popular differences divided by |A| exceeds 3bk/(16Kt). At polynomially bounded k,n, the elementary maximal divisor bound gives K=n^{o(1)}. For k=ceil(n^alpha), b=ceil(n^beta), alpha,beta>0 and alpha+beta<1/j, take q=1+nk; then (nkb+1)^j<=n^(j+1) eventually. Every deficient configuration has a large popular-difference spectrum even after an arbitrary partition into t<=k/8 colors. In particular t=n^{o(1)} forces more than |A| n^{alpha+beta-o(1)} distinct differences, each occurring in a same-color ordered pair at least n^{alpha-o(1)} times. This excludes structured sets with a small popular-difference spectrum even when they have large ordinary difference sets. It does not exclude arbitrary high-spectrum sets.

For an actual deficient interval of nkb slots, take the sparse nk-slot block from ArithmeticKakeya.md. Choose its first k multiples per row and reduce modulo any q>max(n,(k-1)n). The same inequalities hold for the image of its neighborhood, so they apply to unrestricted starting points rather than an average over shifts.

## Independent small audit

The following JS function body exhausts all nonempty direction subsets of [1,n] for n<=3, k in {2,3}, independent starts in {0,1,2}, all labeled partitions of the exact integer union into one or two parts, and every positive u<k. It checks both weighted inequalities and the stronger uncolored versions. This finite audit is not the proof.

```js
let configs=0,partitions=0,thresholds=0,checks=0;
for(let n=1;n<=3;n++)for(let k=2;k<=3;k++)for(let mask=1;mask<1<<n;mask++){
 const D=Array.from({length:n},(_,i)=>i+1).filter(d=>mask>>(d-1)&1),M=(k-1)*n;
 for(let code=0;code<3**D.length;code++){
  let x=code;const rows=D.map(d=>{const a=x%3;x=Math.floor(x/3);return Array.from({length:k},(_,j)=>a+j*d)});
  const A=[...new Set(rows.flat())].sort((a,b)=>a-b),ix=new Map(A.map((v,i)=>[v,i]));configs++;
  for(let t=1;t<=2;t++)for(let col=0;col<t**A.length;col++){
   let y=col;const C=A.map(()=>{let c=y%t;y=Math.floor(y/t);return c});partitions++;
   const r=Array(M+1).fill(0),cap=r.slice();
   for(let i=0;i<A.length;i++)for(let j=i+1;j<A.length;j++)if(C[i]===C[j]&&A[j]-A[i]<=M)r[A[j]-A[i]]++;
   for(const d of D)for(let j=1;j<k;j++)cap[j*d]++;
   const K=Math.max(...cap),L=Math.max(0,Math.ceil(k*(k-t)/(2*t)));
   for(let u=1;u<k;u++){
    thresholds++;
    const B=Array.from({length:k-1},(_,j)=>Math.min(k-j-1,u-1)).reduce((a,b)=>a+b,0);
    const E=Math.max(0,L-B),tail=r.reduce((s,v,h)=>s+cap[h]*Math.max(0,v-u+1),0),pop=r.reduce((s,v,h)=>s+(h>0&&cap[h]>0&&v>=u?cap[h]:0),0);
    if(tail<D.length*E||pop*(k-u)<D.length*E)throw Error("partition");
    checks+=2;
    if(t===1){
     if(tail<D.length*(k-u)*(k-u+1)/2||pop<D.length*(k-u))throw Error("uncolored");
     checks+=2;
    }
   }
  }
 }
}
return {configs,partitions,thresholds,checks,failures:0};
```

Observed result: `{"configs":162,"partitions":4162,"thresholds":7331,"checks":15148,"failures":0}`.

## Live publication checkpoint

Canonical main inspected at 8c15c620afdd224d0fa0bc31a920f775a54c30e6. The two intended paths and proofs/mo-489584.lean returned 404 at that commit. Jobs 47730461658, 47730461659 and 47731977092 remain queued with no artifacts. No new checker verdict is inferred. MO489584 #193210 and the earlier exact-parent #206831 remain open and unmerged; no competing PR was opened. The finite DAG generic replay at 1da3ceb145e59233afc2d5034cf6f617e6e9a2d6 timed out and is not a positive verdict.
