# Growing-length bounds via sums-differences and disjoint pattern thinning

Written proof with an external classical sums-differences theorem and an independently executed finite arithmetic audit. Not a Lean receipt or a solution of Erdős 711(i).

## 1. Finite pattern amplification

Suppose a fixed finite pattern T of l>=2 distinct integer indices in [0,L], with L>=1, has the following property for every finite integer set B: the number of positive e for which some translate of e*T lies in B is at most C |B|^a, with a>=1. Let A be any finite integer set containing a k-term progression of each d in D subset [1,n], and put m=|D|. No condition on the starts. Assume k>=2L+1 and define

    J=floor((k-1)/(2L)),
    K=max_{1<=h<=nJ} #{(d,j):d in D,1<=j<=J,d*j=h},
    rho=min(1,(2*l^2*log(4)/k)^(1/l)).

For nonempty D, the following finite bound holds:

    |A| >= (m J/(2 C K))^(1/a)/(4 rho).             (1)

Proof. For a fixed pair (d,j), within the chosen row of direction d the index translates u+j*T lie in [0,k-1] for every u in [0,k-1-jL]. There are k-jL>=k/2 such starts. Two translates intersect only if u'-u=j(t-t') for some t,t' in T. Thus each translate intersects at most l^2 of the candidate translates, including itself. Greedily select pairwise disjoint copies; at least k/(2l^2) are selected. The row's integer points are distinct, so these copies remain disjoint in A.

Sample B from A, retaining each point independently with probability rho. For each (d,j), the probability that none of the selected copies lies in B is at most (1-rho^l)^(k/(2l^2)) <= 1/4 if rho<1; if rho=1 it is zero. Hence the expected number of unsuccessful pairs is <=mJ/4. By Markov's inequality the probability of losing more than mJ/2 pairs is <=1/2, and that of |B|>4 rho |A| is <=1/4. Some sample has both |B|<=4 rho |A| and at least mJ/2 successful pairs. Every successful pair certifies the direction e=d*j for T in B. A positive e has at most K possible pairs, even if the witnesses overlap. The assumed pattern bound gives mJ/(2K)<=C|B|^a<=C(4rho|A|)^a, proving (1).

Importantly the proof does not require independence across different directions or different dilations. The independent events used inside each fixed (d,j) arise from disjoint copies only.

One always has K<=max_{h<=nJ} tau(h). If D comprises primes >J then K=1: distinct such primes cannot both divide d*j with j<=J. This provides a lossless amplification on that family. The exact multiplication table can be used in place of the divisor bound.

## 2. Explicit applications of classical sums-differences

Katz and Tao, *A new bound on partial sum-sets and difference-sets, and applications to the Kakeya conjecture*, arXiv:math/9906097, prove that for a finite graph G of pairs (x,y), if the cardinalities of the x, y and x+y projections are <=N, then the cardinality of the x-y projection is O(N^(11/6)). With the additional x+2y projection bounded by N, the exponent is 7/4. These are external theorems, not newly proved in this note.

For T={0,1,2}, use x=z and y=z+2e, so x+y=2(z+e) and y-x=2e. Choosing one witness pair per positive e shows the pattern property with a=11/6.

For T={0,3,4,6}, use x=z and y=z+6e. The four projections belong respectively to B, B, 2B, 3B since x+y=2(z+3e), x+2y=3(z+4e). Here 2B and 3B denote scalar dilates, not iterated sumsets. Distinct e give distinct y-x=6e. Therefore the property holds with a=7/4.

For fixed patterns and k sufficiently large, J is comparable to k and 1/rho comparable to k^(1/l), with absolute constants for these two patterns. Formula (1) gives the simultaneous lower bounds

    |A| >> (m/K_3)^(6/11) k^(29/33),
    |A| >> (m/K_4)^(4/7) k^(23/28),

where K_3 and K_4 refer to their respective J. Adjust constants to handle k>=13. For all D and polynomially bounded k,n both K_i are n^o(1) by the standard maximal divisor estimate.

More generally the same amplification applies to any finite rational-projection theorem AK(a): choose integer vectors (r,s) for its fixed slopes with r+s nonzero. A pair x=z+u e, y=z+v e with u!=v has projection (r+s)(z+[(ru+sv)/(r+s)]e). Multiply u,v by a common denominator and add a common integer so that all the resulting indices are nonnegative integers. This gives one fixed T, and x-y distinguishes e. For the Katz–Tao limiting exponent gamma=1.6751308... (largest root of x^3-4x+2), for every fixed delta>0 there is such a finite T and exponent a=gamma+delta. The corresponding constant and l may depend on delta; no uniformity as delta decreases is asserted. In particular even without quantifying l, (1) gives a power of k of at least 1/a in addition to m^(1/a), up to divisor loss. The explicit 3- and 4-point bounds above avoid unspecified projection counts.

## 3. Modular and matching interpretation

For the open modular child choose q>nk, e.g. q=1+nk. Every progression starts at a representative z in [0,q-1] and its integer lift z+jd lies in the representatives of A or their translate by q. Their union B has size 2|A| and realizes the same directions and length. Thus all integer inequalities apply with at most a factor 2 loss, even without a prime modulus.

For full directions D=[1,n] and k=ceil(n^eta), fixed eta>0, the explicit four-point estimate is

    |A| >= n^(4/7 + (23/28)eta - o(1)).

It beats the particular lower exponent min(1/2+3eta/2,2/3+eta) in GrowingLengthIncidence.md for 0<eta<2/19 (solve 4/7-1/2 > (3/2-23/28)eta). The general AK exponent yields the additional bound n^((1+eta)/(gamma+delta)-o(1)), even ignoring the thinning factor. All these estimates are unconditional given the cited classical results; they do NOT approach exponent 1 as eta tends to zero, and do not improve the published n^(4/3) matching exponent. They give an improved lower envelope in the small growing-length regime, not the required near-linear expansion for arbitrary budgets.

To apply directly to a deficient Hall family in an nkb-slot interval, choose a sparse nk-slot block as in ArithmeticKakeya.md and take its first k hits for each d. Its union has size <m/b. Equation (1) implies the necessary obstruction inequality

    b < 4 rho (2 C K/J)^(1/a) m^(1-1/a).

In particular with the explicit four-point pattern, b << K^(4/7) m^(3/7) k^(-23/28) for k sufficiently large. This excludes small deficient families at fixed budgets without hypotheses on shift. The unrestricted large-family case remains open.

## 4. Independent finite sanity audit

The following JavaScript was executed before commit. It verifies the disjoint-copy packing count for the explicit four-point pattern at many lengths/dilations and checks the exact divisor upper bound for the product multiplicities. The classical sums-differences theorem and the probabilistic proof are not verified by this code.

```js
const T=[0,3,4,6];let tested=0,minRatio=Infinity,failures=0;
for(const k of [...Array.from({length:90},(_,i)=>13+i),128,256,512])
for(let j=1;j<=Math.floor((k-1)/12);j++){
 const used=new Set;let count=0;
 for(let u=0;u<=k-1-6*j;u++){
  const pat=T.map(t=>u+t*j);
  if(pat.some(x=>used.has(x)))continue;
  for(const x of pat)used.add(x);count++;
 }
 if(count*32<k)throw Error("packing");
 minRatio=Math.min(minRatio,count/k);tested++;
}
let pairsChecked=0;
for(let n=1;n<=200;n++)for(let J=1;J<=30;J++){
 const cnt=new Map;
 for(let d=1;d<=n;d++)for(let j=1;j<=J;j++)
  cnt.set(d*j,(cnt.get(d*j)||0)+1);
 for(const [e,c] of cnt){
  let tau=0;
  for(let f=1;f*f<=e;f++)if(e%f===0)tau+=f*f===e?1:2;
  if(c>tau)throw Error("capacity");pairsChecked++;
 }
}
console.log({packingCases:tested,minGreedyRatio:minRatio,productCapacityCases:pairsChecked,failures});
```

Observed result: {"packingCases":457,"minGreedyRatio":0.125,"productCapacityCases":4339879,"failures":0}.

## Sources and scope

- Katz–Tao, partial sums and differences: https://arxiv.org/abs/math/9906097
- Katz–Tao, New bounds on Kakeya problems: https://arxiv.org/abs/math/0102135
- Tao, Sum-difference exponents for boundedly many slopes, and rational complexity: https://arxiv.org/abs/2511.15135
- Green–Ruzsa, On the arithmetic Kakeya conjecture: https://doi.org/10.1007/s10998-018-0270-z

No claim of historical novelty for pattern amplification or thinning is made. The finite inequality, explicit dependence on k and D, and lossless prime case are recorded for this worker's research. No upstream filing is appropriate for this partial bound.
