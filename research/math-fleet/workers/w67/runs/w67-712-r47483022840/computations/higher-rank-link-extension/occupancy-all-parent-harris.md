# All-parent Harris repair via exact occupancy partitions

This refines occupancy-exact-group-extrema.md (50268f63b78228be0bd614b45e24a386b5645778) on the disjoint lower strand. Let k=r+g>r>2 and q>=1. The missing rank-r occupancies are initially selected independently with probability p. Independently assign each child a continuous uniform priority. For each initially uncovered parent b add the lowest-priority child among its minimum multinomial weight children. This is a cover of every parent, hence yields a clique-free complement on balanced fibres. Every repair refers to the initial selection only. The exact asymptotic missing weight is divided by q^r.

Let N_b be the number of distinct children and B_b the number of minimum-weight children. For a rank child a let E(a) be all parents for which a is minimum-weight. Conditional on a being absent and on its reversed priority y in [0,1], the event that b selects a has probability v_b y^(B_b-1), where v_b=(1-p)^(N_b-1). Such events increase in the independent other children's absence indicators and ordinary priorities (equivalently use reversed priorities with the opposite monotone order). By the product-measure Harris inequality, their complements are positively associated. Thus the conditional probability of any repair at a is at most 1-product_(b in E(a))(1-v_b y^(B_b-1)).

For any partition of [0,1] into intervals I, the functions 1-v_b y^(B_b-1) are nonnegative and all decreasing in y. The one-variable covariance identity for iid y,y' proves nonnegative covariance of any two such functions; induction, using that products of nonnegative decreasing functions are decreasing, gives E[product f_b | I] >= product E[f_b | I]. On I=[l,h] the mean of y^(B_b-1) is (h^B_b-l^B_b)/(B_b(h-l)). Therefore a valid upper bound on the missing density is p + q^(-r) sum_a w_r(a)(1-p) sum_I |I| [1-product_(b in E(a))(1-v_b mean_I(B_b))]. This applies to all ranks and all gaps. It includes all minimum-weight repairs, not just singleton deletions. Equal weight ties are fully included. For singleton parents (at least g singleton coordinates), the minimum deletion product is 1, and the eligible children are exactly those obtained by deleting g singleton coordinates, so the same partition as the previous proof can be used. Splitting the product into singleton and other parents and using 1-AB<= (1-A)+(1-B) and Bernoulli's inequality recovers an upper bound by the previous singleton-only expression plus the exact non-singleton union bound, which in turn is bounded by the preceding grouped estimates. The new exact expression cannot worsen that mathematical estimate at identical q,p and interval choice.

Exact evaluation by permutation symmetry: each occupancy type is a partition of its rank into at most q positive parts. For a type a of length s with multiplicity counts m_j, its number L(a) of labelled copies equals (q)_s/product_j m_j!, and its individual weight is r!/product_i a_i!. Enumerate deletion vectors for each parent type b by allocating, for each multiplicity class v, numbers of its coordinates to each positive deletion d<=v. The number of labelled deletions represented by such an allocation is the product of the corresponding multinomial coefficients. Its cost numerator is product_i (b_i)_(d_i); multiplying w_k(b) by this product/(k)_g gives child weight. Keep all allocations at the exact minimum cost, including all ties. For each child type a with c eligible deletions from a fixed labelled b, the number of such parents of type b incident to a fixed labelled a is exactly L(b)c/L(a), by double counting and transitivity. Group these integer counts by (N_b,B_b); raise the probability factors to the associated counts. The replay also compares N_b with an independent truncated polynomial product and checks exact labelled mass totals. Independent small labelled enumeration checks all deletion counts, cheapest products, eligible counts and child-type multiplicities.

For the numerical replay use the previous literal q,p on nine parameter pairs, with D=C(t+g,g) for a rank occupancy with t singletons and intervals 0,(D-n+1)/D,...,1 with n=min(D,8). Upward rounded powers and means at scale 10^30 and downward rounded complementary products give a certified upper deficit. Lower bounds are rounded downward to billionths. No explicit large covers, optimality, literature priority or Lean verification claimed. This is not a solution to the exact-density root.

## Executable replay (Node.js)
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
let H=hist(b),N=0n,R=null,B=0n,eligible=new Map();
function walk(i,rem,ways,cost,a){
if(i===H.length){if(rem)return;N+=ways;if(R===null||cost<R){R=cost;B=0n;eligible.clear()}if(cost===R){B+=ways;let k=key(a);eligible.set(k,(eligible.get(k)||0n)+ways)}return}
let [v,m]=H[i];
function group(d,left,rr,w,c,tail){
if(d>Math.min(v,rem)||!rr||!left){walk(i+1,rr,w,c,[...a,...tail,...Array(left).fill(v)]);return}
for(let j=0;j<=Math.min(left,Math.floor(rr/d));j++)group(d+1,left-j,rr-j*d,w*bin(left,j),c*(fac[v]/fac[v-d])**BigInt(j),[...tail,...Array(j).fill(v-d)])
}
group(1,m,rem,ways,cost,[])
}
walk(0,g,1n,1n,[]);
let dp=Array(g+1).fill(0n);dp[0]=1n;for(let v of b){let next=Array(g+1).fill(0n);for(let i=0;i<=g;i++)for(let j=0;j<=Math.min(v,g-i);j++)next[i+j]+=dp[i];dp=next}
if(dp[g]!==N||[...eligible.values()].reduce((x,y)=>x+y,0n)!==B||R===null)throw Error("deletion count");
return {N,R,B,eligible}
}
let directParents=0,directChildren=0;
for(let k=4;k<=8;k++)for(let g=1;g<=k-3;g++)for(let q=1;q<=4;q++)for(let b of comps(k,q)){
let a=b.filter(x=>x).sort((x,y)=>y-x),z=deletions(a,g),N=0n,R=null,B=0n,E=new Map();
for(let d of comps(g,q)){if(d.some((v,i)=>v>b[i]))continue;N++;directChildren++;let cost=d.reduce((c,v,i)=>c*(fac[b[i]]/fac[b[i]-v]),1n);if(R===null||cost<R){R=cost;B=0n;E.clear()}if(cost===R){B++;let t=key(b.map((v,i)=>v-d[i]));E.set(t,(E.get(t)||0n)+1n)}}
if(N!==z.N||R!==z.R||B!==z.B||E.size!==z.eligible.size||[...E].some(([t,n])=>z.eligible.get(t)!==n))throw Error("labelled regression");directParents++
}
function pow(a,n,up){let v=S;const mul=(x,y)=>up?ceil(x*y,S):x*y/S;while(n){if(n&1n)v=mul(v,a);n>>=1n;if(n)a=mul(a,a)}return v}
const results=[];
for(let [r,g,q,p,prior] of input){
let k=r+g,Q=BigInt(q),base=S*(P-BigInt(p))/P,den=Q**BigInt(r)*S,num=den*BigInt(p)/P,rank=new Map(),parentMass=0n,rankMass=0n,parents=0,incidences=0,types=0;
for(let a of parts(r)){if(a.length>q)continue;let L=labels(a,q),W=L*weight(a,r);rankMass+=W;rank.set(a.join(","),{a,L,W,inc:new Map()})}
if(rankMass!==Q**BigInt(r))throw Error("rank mass");
for(let b of parts(k)){if(b.length>q)continue;let L=labels(b,q),W=L*weight(b,k);parentMass+=W;parents++;let z=deletions(b,g);
for(let [t,n] of z.eligible){let a=rank.get(t);if(!a||L*n%a.L!==0n||weight(a.a,r)*fac[k]/fac[r]!==weight(b,k)*z.R)throw Error("incidence or cheapest weight");let M=L*n/a.L,tag=z.N+","+z.B;let row=a.inc.get(tag);if(row)row.M+=M;else a.inc.set(tag,{N:z.N,B:z.B,M});incidences++}
}
if(parentMass!==Q**BigInt(k))throw Error("parent mass");
let vCache=new Map(),powCache=new Map();
function V(n){let v=vCache.get(n);if(v===undefined){v=pow(base,n-1n,true);vCache.set(n,v)}return v}
function endpoint(a,D,B,up){let tag=[a,D,B,up].join(",");let x=powCache.get(tag);if(x===undefined){x=pow(up?ceil(a*S,D):a*S/D,B,up);powCache.set(tag,x)}return x}
for(let x of rank.values()){
if(!x.inc.size)continue;types+=x.inc.size;let t=x.a.filter(v=>v===1).length,D=bin(t+g,g),n=D<8n?D:8n,lo=0n,weighted=0n;
for(let j=n-1n;j>=0n;j--){
let hi=D-j,h=hi-lo,prod=S;
for(let {N,B,M} of x.inc.values()){
// conditional mean of y^(B-1) on [lo/D,hi/D] = D*( (hi/D)^B-(lo/D)^B )/(B*h).
let delta=endpoint(hi,D,B,true)-endpoint(lo,D,B,false),mean=ceil(D*delta,B*h);if(mean>S)mean=S;
let chance=ceil(V(N)*mean,S);if(chance>S)chance=S;prod=prod*pow(S-chance,M,false)/S;if(!prod)break
}
weighted+=h*(S-prod);lo=hi
}
let repair=ceil(base*ceil(weighted,D),S);num+=x.W*repair
}
let lower=Number((den-num)*P/den);if(lower<prior)throw Error("regression "+[r,g,prior,lower]);results.push({r,g,q,p,prior,lower,rankTypes:rank.size,parentTypes:parents,incidences,reverseSignatures:types,upperNumerator:String(num),upperDenominator:String(den)})
}
return {directParents,directChildren,scale:String(S),probabilityDenominator:String(P),results}
}
const input=[[14,2,48,78511370,913563626],[14,3,136,26054148,973259539],[14,4,144,9897102,990048374],[20,2,88,45299696,950760800],[20,3,184,10505774,989198656],[20,4,192,2895703,997086373],[32,2,204,20930959,977514842],[32,3,280,3011999,996895841],[32,4,288,529396,999466348]];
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
      "p": 78511370,
      "prior": 913563626,
      "lower": 913566340,
      "rankTypes": 135,
      "parentTypes": 231,
      "incidences": 231,
      "reverseSignatures": 231,
      "upperNumerator": "29789294991910160194760928955238656474399542077605632",
      "upperDenominator": "344649238497994142121984000000000000000000000000000000"
    },
    {
      "r": 14,
      "g": 3,
      "q": 136,
      "p": 26054148,
      "prior": 973259539,
      "lower": 973259736,
      "rankTypes": 135,
      "parentTypes": 297,
      "incidences": 297,
      "reverseSignatures": 296,
      "upperNumerator": "19802061137957331564698025872538888514429097734418186881840",
      "upperDenominator": "740533512646847684000786415616000000000000000000000000000000"
    },
    {
      "r": 14,
      "g": 4,
      "q": 144,
      "p": 9897102,
      "prior": 990048374,
      "lower": 990050901,
      "rankTypes": 135,
      "parentTypes": 385,
      "incidences": 385,
      "reverseSignatures": 383,
      "upperNumerator": "16400558220928219176146937557244225195759131492290330974816",
      "upperDenominator": "1648446623609512543951043690496000000000000000000000000000000"
    },
    {
      "r": 20,
      "g": 2,
      "q": 88,
      "p": 45299696,
      "prior": 950760800,
      "lower": 950760801,
      "rankTypes": 627,
      "parentTypes": 1002,
      "incidences": 1002,
      "reverseSignatures": 1002,
      "upperNumerator": "38191297963678546203053568103366954575948079309060394336426371892800",
      "upperDenominator": "775627936381895764407110123826159026176000000000000000000000000000000"
    },
    {
      "r": 20,
      "g": 3,
      "q": 184,
      "p": 10505774,
      "prior": 989198656,
      "lower": 989198662,
      "rankTypes": 627,
      "parentTypes": 1255,
      "incidences": 1255,
      "reverseSignatures": 1254,
      "upperNumerator": "21371451131472093010749368333444942535504023393325651817718072492752946560",
      "upperDenominator": "1978592963202085590291836779089567104867762176000000000000000000000000000000"
    },
    {
      "r": 20,
      "g": 4,
      "q": 192,
      "p": 2895703,
      "prior": 997086373,
      "lower": 997086382,
      "rankTypes": 627,
      "parentTypes": 1575,
      "incidences": 1575,
      "reverseSignatures": 1573,
      "upperNumerator": "13503835758815538834076399231111205140523984353066923967090564511139686400",
      "upperDenominator": "4634731441075338416738293031299172154501758976000000000000000000000000000000"
    },
    {
      "r": 32,
      "g": 2,
      "q": 204,
      "p": 20930959,
      "prior": 977514842,
      "lower": 977514842,
      "rankTypes": 8349,
      "parentTypes": 12310,
      "incidences": 12310,
      "reverseSignatures": 12310,
      "upperNumerator": "1819957681191635890182082715075581670066191723971610094479784181151290936408736142598311295687992347392",
      "upperDenominator": "80940402110588260395080626631500039499143841333770386777255552430915977216000000000000000000000000000000"
    },
    {
      "r": 32,
      "g": 3,
      "q": 280,
      "p": 3011999,
      "prior": 996895841,
      "lower": 996895842,
      "rankTypes": 8349,
      "parentTypes": 14883,
      "incidences": 14883,
      "reverseSignatures": 14882,
      "upperNumerator": "6324128789550295480237412049364576327778861954468707628450598278392781269213895982808890206471672935436800",
      "upperDenominator": "2037309465469986637952950285730007515043305881600000000000000000000000000000000000000000000000000000000000000"
    },
    {
      "r": 32,
      "g": 4,
      "q": 288,
      "p": 529396,
      "prior": 999466348,
      "lower": 999466349,
      "rankTypes": 8349,
      "parentTypes": 17977,
      "incidences": 17977,
      "reverseSignatures": 17975,
      "upperNumerator": "2678036641526763278230540549553873268046419435586267474064683366319863774259297493441394170455048355840000",
      "upperDenominator": "5018334525434136811493953138144741159882001256815483119742446357749531993440256000000000000000000000000000000"
    }
  ]
}
```
