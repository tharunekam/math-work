# All-rank selected-child retention Harris improvement

Disjoint repeated-fibre lower strand; Erdos712 root IN_PROGRESS. Prior full-partition certificate pinned at 303f1479b8ceecc65ff5c379c0625134c7621a64, path occupancy-full-partition-harris.md. This refinement works for every k>r>2, q>=1, arbitrary independent probabilities and arbitrary positive child weights. No exact root or Lean verification claimed.

Let A_r and A_k be the labelled nonnegative occupancy vectors of respective coordinate sums r and k. A parent b contains a child a iff a<=b coordinatewise. Independently select each child with probability p_a and independently give every child a continuous uniform priority U_a. For each parent choose the minimum-weight selected child if there is one, breaking ties by minimum priority; otherwise choose its minimum-weight child among all its children, breaking ties by the same priorities. The union of choices covers every parent. Compared with the previous construction (keep all selected children and repair uncovered parents), this is a subset, with exactly the same repair choices on uncovered parents. Blow up the q fibres equally; the limiting weight of a is r!/(q^r prod_i a_i!).

Condition on a selected and U_a=y. For each parent b containing a, the event that b chooses a has probability

  H_b(a,y) = prod_{c in children(b): w_c<w_a}(1-p_c) * prod_{c in children(b), c!=a: w_c=w_a}(1-y p_c).

Indeed each cheaper child must be absent, and each equal-weight other child must be absent or have priority greater than y. These are increasing events in the independent absence indicators and other-child priorities, and their complements are decreasing. Harris (or induction using the elementary product-measure covariance identity) implies that the probability no parent chooses a, conditional on a selected and U_a=y, is at least prod_{b contains a}(1-H_b(a,y)). The product is nonnegative and nondecreasing in y. Consequently the old upper expected missing mass can be reduced by at least

  sum_a w_a p_a integral_0^1 prod_{b contains a}(1-H_b(a,y)) dy.

Here use normalized weights in the sum. For a absent the previous repair estimate is unchanged. The result is also valid for q<k or p_a=0,1. A lower Riemann sum on sixteen equal intervals gives an exact rational lower bound on the saving. For permutation-invariant probabilities/weights group by sorted positive partition; for each parent partition b with L(b) labelled permutations and c child occurrences of type a, there are L(b)c/L(a) labelled parents of that type containing each fixed labelled child a, by double counting and transitivity. In the formula exclude the central child exactly once from the equal-weight histogram. The replay checks full deletion histograms and reverse incidences on small labelled cases, uses upward rounding for H and downward rounding for its complementary product and saving, and subtracts only the certified saving from the preceding exact upper numerator (the prior receipt is a dependency, not re-executed here). The prior published probabilities are unchanged. No explicit large cover, global optimum or literature priority claimed.

## Literal replay (Node.js)

Extract the following code into a JS file and pass the prior pinned markdown as its argument. The prior input and receipt are parsed as JSON, not executed.

```js
function replay(input,receipt){
  const S=10n**30n,P=1000000000n,D=16n,ceil=(a,b)=>(a+b-1n)/b;
  const fac=[1n];for(let i=1;i<=50;i++)fac.push(fac[i-1]*BigInt(i));
  function bin(n,j){if(j<0||j>n)return 0n;j=Math.min(j,n-j);let x=1n;for(let i=1;i<=j;i++)x=x*BigInt(n-i+1)/BigInt(i);return x}
  function* parts(n,max=n,a=[]){if(!n){yield a;return}for(let i=Math.min(n,max);i>=1;i--)yield*parts(n-i,i,[...a,i])}
  function* comps(n,q,a=[]){if(q===1){yield [...a,n];return}for(let i=0;i<=n;i++)yield*comps(n-i,q-1,[...a,i])}
  function hist(a){let h=[];for(let x of a){if(h.length&&h[h.length-1][0]===x)h[h.length-1][1]++;else h.push([x,1])}return h}
  const key=a=>a.filter(x=>x>0).sort((a,b)=>b-a).join(",");
  function labels(a,q){let x=1n;for(let i=0;i<a.length;i++)x*=BigInt(q-i);for(let [,m] of hist(a))x/=fac[m];return x}
  function weight(a,n){return fac[n]/a.reduce((x,v)=>x*fac[v],1n)}
  function children(b,g){
    let H=hist(b),counts=new Map();
    function walk(i,rem,ways,a){
      if(i===H.length){if(rem)return;let t=key(a);counts.set(t,(counts.get(t)||0n)+ways);return}
      let [v,m]=H[i];
      function group(d,left,rr,w,tail){
        if(d>Math.min(v,rem)||!rr||!left){walk(i+1,rr,w,[...a,...tail,...Array(left).fill(v)]);return}
        for(let j=0;j<=Math.min(left,Math.floor(rr/d));j++)group(d+1,left-j,rr-j*d,w*bin(left,j),[...tail,...Array(j).fill(v-d)])
      }
      group(1,m,rem,ways,[])
    }
    walk(0,g,1n,[]);return counts
  }
  let directParents=0,directChildren=0,reverseChecks=0;
  for(let k=4;k<=8;k++)for(let g=1;g<=k-3;g++)for(let q=1;q<=4;q++){
    const direct=new Map(),pred=new Map();
    for(let b of comps(k,q)){
      let z=children(b.filter(x=>x).sort((x,y)=>y-x),g), C=new Map();
      for(let d of comps(g,q)){if(d.some((v,i)=>v>b[i]))continue;directChildren++;let a=b.map((v,i)=>v-d[i]),t=key(a);C.set(t,(C.get(t)||0n)+1n);let u=a.join(",");direct.set(u,(direct.get(u)||0n)+1n)}
      if(C.size!==z.size||[...C].some(([t,n])=>z.get(t)!==n))throw Error("histogram regression");directParents++;
    }
    for(let b of parts(k)){if(b.length>q)continue;let L=labels(b,q);for(let [t,n] of children(b,g))pred.set(t,(pred.get(t)||0n)+L*n)}
    for(let [a,n] of direct){let t=key(a.split(",").map(Number)),L=labels(t.split(",").map(Number),q);if(pred.get(t)!==n*L)throw Error("reverse incidence regression");reverseChecks++}
  }
  function pow(a,n,up){if(n<0n)throw Error("negative exponent");let v=S;const mul=(x,y)=>up?ceil(x*y,S):x*y/S;while(n){if(n&1n)v=mul(v,a);n>>=1n;if(n)a=mul(a,a)}return v}
  const results=[];
  for(let row of input){
    const [r,g,q]=row,lit=row[7],k=r+g,den=BigInt(q)**BigInt(r),rank=new Map(),prev=receipt.results.find(x=>x.r===r&&x.g===g);
    if(!prev||prev.best!==prev.improved.lower)throw Error("prior candidate not best");
    for(let a of parts(r)){if(a.length>q)continue;let t=a.join(","),L=labels(a,q),w=weight(a,r),p=BigInt(lit[t])*S/P;rank.set(t,{L,w,p,inc:[]})}
    if([...rank.values()].reduce((z,a)=>z+a.L*a.w,0n)!==den)throw Error("rank mass");
    let incidences=0,parentTypes=0,parentMass=0n;
    for(let b of parts(k)){if(b.length>q)continue;let L=labels(b,q),C=[...children(b,g)].map(([t,n])=>({t,n,a:rank.get(t)}));parentTypes++;parentMass+=L*weight(b,k);
      if(C.some(x=>!x.a))throw Error("child type");
      const par={C,cache:new Map()};
      for(let {t,n,a} of C){if(L*n%a.L)throw Error("nonintegral incidence");a.inc.push({par,M:L*n/a.L,t});incidences++}
    }
    if(parentMass!==BigInt(q)**BigInt(k))throw Error("parent mass");
    let saving=0n,positiveTypes=0,nonzeroBins=0;
    for(let a of rank.values()){
      if(!a.p)continue;
      let subtotal=0n;
      for(let j=0n;j<D;j++){
        let prod=S;
        for(let {par,M,t} of a.inc){
          let cacheKey=a.w+","+j, v=par.cache.get(cacheKey);
          // Product for all cheaper and equal-weight children including the central child.
          // Compute central exclusion directly, to avoid division by zero or directed-rounding ambiguity.
          let chance=S;
          for(let x of par.C){if(x.a.w>a.w)continue;let n=x.n-(x.t===t?1n:0n);if(!n)continue;
            let f=x.a.w<a.w?S-x.a.p:S-x.a.p*j/D; // S divisible by 16
            chance=ceil(chance*pow(f,n,true),S);if(!chance)break;
          }
          prod=prod*pow(S-chance,M,false)/S;if(!prod)break;
        }
        if(prod)nonzeroBins++;
        subtotal+=prod;
      }
      const save=a.L*a.w*(a.p*(subtotal/D)/S);
      if(save)positiveTypes++;
      saving+=save;
    }
    const old=BigInt(prev.improved.upperNumerator),oldDen=BigInt(prev.improved.upperDenominator);
    if(oldDen!==den*S||saving>old)throw Error("prior receipt mismatch");
    const upper=old-saving,lower=Number((den*S-upper)*P/(den*S));
    results.push({r,g,q,previous:prev.best,lower,upperNumerator:String(upper),upperDenominator:String(den*S),certifiedSavingNumerator:String(saving),positiveTypes,nonzeroBins,incidences,parentTypes});
  }
  return {scale:String(S),priorityBins:Number(D),directParents,directChildren,reverseChecks,results}
}
const fs=require("node:fs");
const prior=fs.readFileSync(process.argv[2],"utf8");
const input=JSON.parse(prior.split("\n").find(x=>x.startsWith("const input=")).slice(12,-1));
const receipt=JSON.parse(prior.split("\x60\x60\x60json\n")[1].split("\n\x60\x60\x60")[0]);
console.log(JSON.stringify(replay(input,receipt),null,2));
```

## Executed receipt

```json
{
  "scale": "1000000000000000000000000000000",
  "priorityBins": 16,
  "directParents": 2344,
  "directChildren": 10564,
  "reverseChecks": 1056,
  "results": [
    {
      "r": 14,
      "g": 2,
      "q": 48,
      "previous": 918644480,
      "lower": 918852522,
      "upperNumerator": "27967416421905568349878755251666736188023683389462688",
      "upperDenominator": "344649238497994142121984000000000000000000000000000000",
      "certifiedSavingNumerator": "71701477908454574047736437807974897268501705321920",
      "positiveTypes": 44,
      "nonzeroBins": 236,
      "incidences": 1328,
      "parentTypes": 231
    },
    {
      "r": 14,
      "g": 3,
      "q": 136,
      "previous": 976921415,
      "lower": 976987458,
      "upperNumerator": "17041558302545296557284886266749931084667787706691658272640",
      "upperDenominator": "740533512646847684000786415616000000000000000000000000000000",
      "certifiedSavingNumerator": "48907196917038354921271340801505231063767252426518809600",
      "positiveTypes": 7,
      "nonzeroBins": 18,
      "incidences": 2800,
      "parentTypes": 297
    },
    {
      "r": 14,
      "g": 4,
      "q": 144,
      "previous": 993160068,
      "lower": 993171076,
      "upperNumerator": "11257115340204017955124944964238889786022394945572545257088",
      "upperDenominator": "1648446623609512543951043690496000000000000000000000000000000",
      "certifiedSavingNumerator": "18147070756030907012080736280866099326474551725046988800",
      "positiveTypes": 1,
      "nonzeroBins": 4,
      "incidences": 5271,
      "parentTypes": 385
    },
    {
      "r": 20,
      "g": 2,
      "q": 88,
      "previous": 952960339,
      "lower": 953051775,
      "upperNumerator": "36414354231436694313674731608901526751152307538380957016287983538400",
      "upperDenominator": "775627936381895764407110123826159026176000000000000000000000000000000",
      "certifiedSavingNumerator": "70920348748427354417709100729249533495606283598121861554825259840",
      "positiveTypes": 114,
      "nonzeroBins": 432,
      "incidences": 7797,
      "parentTypes": 1002
    },
    {
      "r": 20,
      "g": 3,
      "q": 184,
      "previous": 990413404,
      "lower": 990430069,
      "upperNumerator": "18934997500335349339247339937728305843456189934925646903416874856425385440",
      "upperDenominator": "1978592963202085590291836779089567104867762176000000000000000000000000000000",
      "certifiedSavingNumerator": "32971937407248980078629114117757526690582646009499054506767365012582400",
      "positiveTypes": 13,
      "nonzeroBins": 31,
      "incidences": 17843,
      "parentTypes": 1255
    },
    {
      "r": 20,
      "g": 4,
      "q": 192,
      "previous": 997866812,
      "lower": 997868847,
      "upperNumerator": "9877321779106059873500431056180617761888249928648180087958833181919879680",
      "upperDenominator": "4634731441075338416738293031299172154501758976000000000000000000000000000000",
      "certifiedSavingNumerator": "9428202244356091988198010834112422021763466099662385488395082137600000",
      "positiveTypes": 3,
      "nonzeroBins": 7,
      "incidences": 35781,
      "parentTypes": 1575
    }
  ]
}
```
