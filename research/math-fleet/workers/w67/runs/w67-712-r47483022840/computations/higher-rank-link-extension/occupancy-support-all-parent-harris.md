# Support-dependent all-parent Harris repair

This extends occupancy-all-parent-harris.md on the disjoint lower-construction strand. Fix k=r+g>r>2 and q>=1. Let a rank-r occupancy a have support s(a), multinomial weight w(a)=r!/prod a_i!, and independent initial missing probability p_{s(a)} in [0,1]. Give each child an independent continuous uniform priority. For every initially uncovered k-parent b, add its lowest-priority minimum-weight child (ties in weight, not priority). All parents are now covered, so the complement is clique-free on q balanced fibres. Its limiting missing weight is q^{-r} times the total missing multinomial weight. The expectation bounds the minimum of the finite set of possible covers.

Let D(b) be the distinct rank children, N_{b,s}=#{c in D(b):s(c)=s}, B_b the number of minimum-weight children, E(a) the parents having a as a minimum-weight child. Conditional on a being absent and on its reversed priority y, the event that b repairs with a has probability

    v_{b,s(a)} y^(B_b-1),   v_{b,s}=prod_t (1-p_t)^(N_{b,t}-1_{t=s}).

Here b belongs to E(a), so the subtracted exponent is nonnegative; use 0^0=1. When p_s=1 the corresponding repair contribution is zero without conditioning on a null event. Each event depends monotonically on other children's absence indicators and priorities in the same product order. Harris applied to complements bounds the probability of any repair by one minus the product of complementary probabilities. On an interval I=[l,h], each function 1-v y^(B-1) is nonnegative decreasing. By the covariance identity for iid real variables, its product mean is at least the product of means (induct on the number of factors). Thus the following is an all-rank upper bound on missing density:

    q^(-r) sum_a w(a) [p_s + (1-p_s) sum_I |I| (1 - prod_{b in E(a)} (1-v_{b,s} (h^B_b-l^B_b)/(B_b(h-l))))].

Any interval partition can be used separately for each a. At uniform p this specializes to the previous all-parent Harris estimator. This generalizes further to any independent child probabilities by replacing v with the product of other children's absence probabilities.

Compute by occupancy partitions, using L(a)=(q)_{s(a)}/prod_j m_j(a)! labelled copies. For each parent b, enumerate bounded deletion allocations by coordinate multiplicity classes, recording counts N_{b,t}, the minimum deletion product prod_i (b_i)_{d_i}, all tied minimum child types and B_b. Each allocation contributes the exact number of labelled deletions, a product of multinomial coefficients within the classes. For each minimum child type a with c eligible deletions from a fixed labelled b, reverse incidence count M=L(b)c/L(a) is an integer by transitivity and double counting; the factor for b is raised to M. Independently enumerate all labelled parents and deletion vectors for k=4..8, q=1..4, 1<=g<=k-3, and compare all counts, including the newly required support histogram.

Probability discovery: sixteen approximate coordinate sweeps on the simpler union-bound objective (initial mass + sum_b cheapest weight times prod_t (1-p_t)^N_{b,t}), minimizing each convex coordinate by derivative bisection. This optimization is only a heuristic to produce the literal billionth-grid vectors; the certificate below uses no floating-point optimization. The original q and interval partition (up to eight intervals adapted to D=binomial(singletons+g,g)) are retained. Exact integer powers rounded upward for absence/means and downward for complementary products at scale 10^30 certify the rational bounds. The final billionth rounding is downward. All six previous all-parent bounds reproduced exactly, all six improve. No explicit large cover enumeration, global optimum, literature priority or Lean verdict is claimed. Root IN_PROGRESS.

## Executable exact replay (Node.js)
```js
function replay(input){
const S=10n**30n,P=1000000000n,ceil=(a,b)=>(a+b-1n)/b;
const fac=[1n];for(let i=1;i<=50;i++)fac.push(fac[i-1]*BigInt(i));
function bin(n,j){if(j<0||j>n)return 0n;j=Math.min(j,n-j);let x=1n;for(let i=1;i<=j;i++)x=x*BigInt(n-i+1)/BigInt(i);return x}
function* parts(n,max=n,a=[]){if(!n){yield a;return}for(let i=Math.min(n,max);i>=1;i--)yield*parts(n-i,i,[...a,i])}
function* comps(n,q,a=[]){if(q===1){yield [...a,n];return}for(let i=0;i<=n;i++)yield*comps(n-i,q-1,[...a,i])}
function hist(a){let h=[];for(let x of a){if(h.length&&h[h.length-1][0]===x)h[h.length-1][1]++;else h.push([x,1])}return h}
const key=a=>a.filter(x=>x>0).sort((a,b)=>b-a).join(",");
function labels(a,q){let x=1n;for(let i=0;i<a.length;i++)x*=BigInt(q-i);for(let [,m] of hist(a))x/=fac[m];return x}
function weight(a,n){return fac[n]/a.reduce((x,v)=>x*fac[v],1n)}
function deletions(b,g){
let H=hist(b),N=0n,R=null,B=0n,E=new Map(),counts=new Map();
function walk(i,rem,ways,cost,a){
if(i===H.length){if(rem)return;N+=ways;let t=key(a),s=a.filter(x=>x>0).length;counts.set(s,(counts.get(s)||0n)+ways);
if(R===null||cost<R){R=cost;B=0n;E.clear()}if(cost===R){B+=ways;E.set(t,(E.get(t)||0n)+ways)}return}
let [v,m]=H[i];
function group(d,left,rr,w,c,tail){
if(d>Math.min(v,rem)||!rr||!left){walk(i+1,rr,w,c,[...a,...tail,...Array(left).fill(v)]);return}
for(let j=0;j<=Math.min(left,Math.floor(rr/d));j++)group(d+1,left-j,rr-j*d,w*bin(left,j),c*(fac[v]/fac[v-d])**BigInt(j),[...tail,...Array(j).fill(v-d)])
}
group(1,m,rem,ways,cost,[])
}
walk(0,g,1n,1n,[]);
return {N,R,B,E,counts}
}
let directParents=0,directChildren=0;
for(let k=4;k<=8;k++)for(let g=1;g<=k-3;g++)for(let q=1;q<=4;q++)for(let b of comps(k,q)){
let z=deletions(b.filter(x=>x).sort((x,y)=>y-x),g),N=0n,R=null,B=0n,E=new Map(),C=new Map();
for(let d of comps(g,q)){if(d.some((v,i)=>v>b[i]))continue;N++;directChildren++;let cost=d.reduce((c,v,i)=>c*(fac[b[i]]/fac[b[i]-v]),1n);let a=b.map((v,i)=>v-d[i]),s=a.filter(x=>x>0).length;C.set(s,(C.get(s)||0n)+1n);if(R===null||cost<R){R=cost;B=0n;E.clear()}if(cost===R){B++;let t=key(a);E.set(t,(E.get(t)||0n)+1n)}}
if(N!==z.N||R!==z.R||B!==z.B||E.size!==z.E.size||[...E].some(([t,n])=>z.E.get(t)!==n)||C.size!==z.counts.size||[...C].some(([s,n])=>z.counts.get(s)!==n))throw Error("labelled regression");directParents++
}
function pow(a,n,up){if(n<0n)throw Error("negative exponent");let v=S;const mul=(x,y)=>up?ceil(x*y,S):x*y/S;while(n){if(n&1n)v=mul(v,a);n>>=1n;if(n)a=mul(a,a)}return v}
let results=[];
for(let [r,g,q,p0,prior,literal,expected] of input){
if(literal.length!==r+1||literal.some(x=>!Number.isSafeInteger(x)||x<0||x>1e9))throw Error("bad p");
const Q=BigInt(q),k=r+g,den=Q**BigInt(r),rank=new Map(),mass=Array(r+1).fill(0n),parents=[];let parentMass=0n;
for(let a of parts(r)){if(a.length>q)continue;let L=labels(a,q),W=L*weight(a,r);rank.set(a.join(","),{a,L,W,inc:[]});mass[a.length]+=W}
if(mass.reduce((a,b)=>a+b,0n)!==den)throw Error("rank mass");
for(let b of parts(k)){if(b.length>q)continue;let L=labels(b,q),W=L*weight(b,k);parentMass+=W;let z=deletions(b,g);
let par={C:[...z.counts],B:z.B};parents.push(par);
for(let [t,n] of z.E){let a=rank.get(t);if(!a||L*n%a.L!==0n||weight(a.a,r)*fac[k]/fac[r]!==weight(b,k)*z.R)throw Error("incidence");a.inc.push({par,M:L*n/a.L})}
}
if(parentMass!==Q**BigInt(k))throw Error("parent mass");
function certify(lit){
let base=lit.map(x=>S*(P-BigInt(x))/P),num=mass.reduce((v,w,s)=>v+w*(S-base[s]),0n),vCache=new Map(),pc=new Map();
function V(par,s){let a=vCache.get(par);if(!a){a=new Map();vCache.set(par,a)}if(!a.has(s)){let v=S;for(let [t,n] of par.C)v=ceil(v*pow(base[t],n-(t===s?1n:0n),true),S);a.set(s,v)}return a.get(s)}
function endpoint(a,D,B,up){let tag=[a,D,B,up].join(",");if(!pc.has(tag))pc.set(tag,pow(up?ceil(a*S,D):a*S/D,B,up));return pc.get(tag)}
for(let x of rank.values()){
let s=x.a.length;if(!x.inc.length||!base[s])continue;
let t=x.a.filter(v=>v===1).length,D=bin(t+g,g),n=D<8n?D:8n,lo=0n,weighted=0n;
for(let j=n-1n;j>=0n;j--){let hi=D-j,h=hi-lo,prod=S;
for(let {par,M} of x.inc){let B=par.B,delta=endpoint(hi,D,B,true)-endpoint(lo,D,B,false),mean=ceil(D*delta,B*h);if(mean>S)mean=S;let chance=ceil(V(par,s)*mean,S);if(chance>S)chance=S;prod=prod*pow(S-chance,M,false)/S;if(!prod)break}
weighted+=h*(S-prod);lo=hi}
num+=x.W*ceil(base[s]*ceil(weighted,D),S)
}
return {lower:Number((den*S-num)*P/(den*S)),upperNumerator:String(num),upperDenominator:String(den*S)}
}
let uniform=certify(Array(r+1).fill(p0));if(uniform.lower!==prior)throw Error("uniform regression");
let optimized=certify(literal);if(optimized.lower!==expected||optimized.lower<=prior)throw Error("certificate regression");results.push({r,g,q,p0,prior,uniform:uniform.lower,literal,rankTypes:rank.size,parentTypes:parents.length,...optimized})
}
return {directParents,directChildren,scale:String(S),probabilityDenominator:String(P),results}
}
const input=[[14,2,48,78511370,913566340,[0,0,1000000000,393470536,559126862,356874020,268876032,202718593,158702455,127584855,104658251,87334736,73947975,63400010,54946571],918554529],[14,3,136,26054148,973259736,[0,0,1000000000,49965717,638565195,263590040,178863732,121211268,85716465,62755757,47235572,36408730,28643855,22937695,18653591],976905677],[14,4,144,9897102,990050901,[0,0,1000000000,0,1000000000,91580099,103889991,60265178,38664958,25867468,17930023,12805830,9386115,7036090,5379014],993156363],[20,2,88,45299696,950760801,[0,0,1000000000,174911398,1000000000,117989055,347133525,243888124,194561710,156966556,129152292,108095561,91727353,78770346,68352051,59857635,52845279,46991710,42056437,37857812,34256706],952914272],[20,3,184,10505774,989198662,[0,1000000000,208113342,1000000000,1000000000,0,1000000000,58825530,101757666,70973399,53691655,41410021,32587923,26086103,21197237,17454226,14541982,12243177,10404893,8917560,7701350],990407333],[20,4,192,2895703,997086382,[0,1000000000,150095351,1000000000,0,383792204,0,9418876,251283373,3620456,23645861,14497330,10851642,8114666,6201044,4817633,3799390,3036660,2456333,2008511,1658488],997865760]];
console.log(JSON.stringify(replay(input),null,2));
```

## Executed receipt
```json
{
  "directParents": 2344,
  "directChildren": 10564,
  "scale": "1000000000000000000000000000000",
  "probabilityDenominator": "1000000000",
  "results": [
    {
      "r": 14,
      "g": 2,
      "q": 48,
      "p0": 78511370,
      "prior": 913566340,
      "uniform": 913566340,
      "literal": [
        0,
        0,
        1000000000,
        393470536,
        559126862,
        356874020,
        268876032,
        202718593,
        158702455,
        127584855,
        104658251,
        87334736,
        73947975,
        63400010,
        54946571
      ],
      "rankTypes": 135,
      "parentTypes": 231,
      "lower": 918554529,
      "upperNumerator": "28070119321259762987568776586461031758229762090148032",
      "upperDenominator": "344649238497994142121984000000000000000000000000000000"
    },
    {
      "r": 14,
      "g": 3,
      "q": 136,
      "p0": 26054148,
      "prior": 973259736,
      "uniform": 973259736,
      "literal": [
        0,
        0,
        1000000000,
        49965717,
        638565195,
        263590040,
        178863732,
        121211268,
        85716465,
        62755757,
        47235572,
        36408730,
        28643855,
        22937695,
        18653591
      ],
      "rankTypes": 135,
      "parentTypes": 297,
      "lower": 976905677,
      "upperNumerator": "17102119471248327753959076736991956909800281308654398272560",
      "upperDenominator": "740533512646847684000786415616000000000000000000000000000000"
    },
    {
      "r": 14,
      "g": 4,
      "q": 144,
      "p0": 9897102,
      "prior": 990050901,
      "uniform": 990050901,
      "literal": [
        0,
        0,
        1000000000,
        0,
        1000000000,
        91580099,
        103889991,
        60265178,
        38664958,
        25867468,
        17930023,
        12805830,
        9386115,
        7036090,
        5379014
      ],
      "rankTypes": 135,
      "parentTypes": 385,
      "lower": 993156363,
      "upperNumerator": "11281369930800422968648280791546004491643612401666917651072",
      "upperDenominator": "1648446623609512543951043690496000000000000000000000000000000"
    },
    {
      "r": 20,
      "g": 2,
      "q": 88,
      "p0": 45299696,
      "prior": 950760801,
      "uniform": 950760801,
      "literal": [
        0,
        0,
        1000000000,
        174911398,
        1000000000,
        117989055,
        347133525,
        243888124,
        194561710,
        156966556,
        129152292,
        108095561,
        91727353,
        78770346,
        68352051,
        59857635,
        52845279,
        46991710,
        42056437,
        37857812,
        34256706
      ],
      "rankTypes": 627,
      "parentTypes": 1002,
      "lower": 952914272,
      "upperNumerator": "36521006006173795501760138665534794752505471086468634109838266943200",
      "upperDenominator": "775627936381895764407110123826159026176000000000000000000000000000000"
    },
    {
      "r": 20,
      "g": 3,
      "q": 184,
      "p0": 10505774,
      "prior": 989198662,
      "uniform": 989198662,
      "literal": [
        0,
        1000000000,
        208113342,
        1000000000,
        1000000000,
        0,
        1000000000,
        58825530,
        101757666,
        70973399,
        53691655,
        41410021,
        32587923,
        26086103,
        21197237,
        17454226,
        14541982,
        12243177,
        10404893,
        8917560,
        7701350
      ],
      "rankTypes": 627,
      "parentTypes": 1255,
      "lower": 990407333,
      "upperNumerator": "18979983394164004700362897074084606160269822210866109342251749600058423968",
      "upperDenominator": "1978592963202085590291836779089567104867762176000000000000000000000000000000"
    },
    {
      "r": 20,
      "g": 4,
      "q": 192,
      "p0": 2895703,
      "prior": 997086382,
      "uniform": 997086382,
      "literal": [
        0,
        1000000000,
        150095351,
        1000000000,
        0,
        383792204,
        0,
        9418876,
        251283373,
        3620456,
        23645861,
        14497330,
        10851642,
        8114666,
        6201044,
        4817633,
        3799390,
        3036660,
        2456333,
        2008511,
        1658488
      ],
      "rankTypes": 627,
      "parentTypes": 1575,
      "lower": 997865760,
      "upperNumerator": "9891626798566211550989933568601019433386838098746243054881456787607533440",
      "upperDenominator": "4634731441075338416738293031299172154501758976000000000000000000000000000000"
    }
  ]
}
```
