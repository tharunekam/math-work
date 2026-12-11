# Exact real-score capacity join by interval-certified residue potentials (all ranks)

Disjoint W67 lower strand. Root IN_PROGRESS. The previous rational score optimizer used floor(S*delta^(-1/(r-1))). Here we certify the optimizer of the actual algebraic scores for a fixed finite collection of certified missing-density bounds, not just the rounded scores. This is not an exact Turan density claim.

## Theorem and certificate

Fix r>2, e=r-1. For each physical block of capacity a_i with certified missing-density upper bound delta_i>0, let s_i=delta_i^(-1/e). Include the empty r-graph at capacity r-1 and score 1. Include a slack type (capacity 1, score 0), not a physical block. For an exact capacity q=k-1 and nonnegative integer count vector c with sum a_i*c_i=q, let s(c)=sum c_i*s_i. As established by the capacity-join construction and Holder inequality, the best missing-density certificate for this fixed multiset and given deficit bounds is s(c)^(-e), with masses proportional to each individual s_i; approximate real masses by rational sizes and take limits.

Pick best ratio W/A=s_b/a_b, with A=a_b. Exact positive-power comparisons certify the best ratio: compare delta_i*a_i^e, taking the smallest. Define ell_i=a_i*W-A*s_i>=0, and ell(c)=cap(c)*W-A*s(c). Suppose for each residue j modulo A there is a witness vector c_j>=0 with cap(c_j)=C_j congruent to j, c_0=0, and write L_j=ell(c_j). It suffices to verify the finite edge inequalities
 L_(j+a_i mod A) <= L_j+ell_i.
Indeed summing these along the sequence of types in any packing telescopes to ell(c)>=L_(q mod A), starting at residue 0. Thus whenever q>=C_j and q mod A=j, the witness c_j plus (q-C_j)/A best-type blocks attains the lower loss L_j. The maximum real score is EXACTLY (qW-L_j)/A. This proves eventual periodic score increments W, with threshold max C_j, irrespective of whether a particular algorithm found lexicographically shortest witnesses. For smaller capacities, witness vectors d_q with d_0=0, cap(d_q)=q, and s(d_q)>=s(d_(q-a_i))+s_i for every eligible i certify exact optimality by induction. The exact optimization is restricted to the pinned deficit bounds and block catalogue.

Each loss/score comparison is a signed integer linear combination of the scores, after cancellation of common terms. For certified rational intervals l_i <= S*s_i <= u_i, a lower bound for sum v_i*S*s_i is sum_(v_i>=0) v_i*l_i + sum_(v_i<0) v_i*u_i. The opposite choices give the upper bound. Proving the lower bound nonnegative certifies the exact real comparison, even when scores are irrational. The interval method may fail to resolve algebraic equalities in general: do not claim exact optimization in unresolved instances. Identically zero coefficients or degenerate exact intervals resolve many ties. The root intervals are certified by integer powers, not floating point. The residue candidate search uses floor scores only to locate witnesses; the real-score Bellman checks are the independent proof. Exact best ratio is checked by cross products of positive integer powers. The dynamic-programming candidate search likewise needs independent signed interval checks for each predecessor.

## Instances and numerical improvements

Inputs: prior occupancy-capacity-residue-optimizer.md blob 0a8dd873f49973fda6d664e7382fcc065afce5f7, occupancy-variable-fibre-alteration.md blob c88b8b88c55d146ff61e0c097ce5b779e70a09da, both at 84c685c5c232443ee75a52f2bd274597424cef06. Rank 14/20 retain four prior physical types and add the empty r-graph. Other five ranks use three variable-fibre repeated-fibre deficit inputs plus empty. The prior physical certificates are pinned, not rerun. Scale 10^30, compare prior restricted roster without empty block using its old 10^12 score intervals (upper endpoint floor+1). Strict comparisons against this upper DP bound establish improvements even over the old roster with optimally allocated real masses, not merely over its previous rounded certificate. Empty-only examples recover classical constructions; no literature-best claim. For all seven finite catalogues every edge and prefix comparison certified; residue extension agrees with independently optimized DP through capacity 2000. The reported rational density bound uses floor-score masses and the earlier weighted sum bound, so is downward-rounded even though the optimizer of the exact real scores is certified. No upper-bound strand or Lean root claim.

## Literal replay (Node.js)

Extract the code, pass the two pinned markdown files in the stated order.
```js
function replay(docs) {
 const parse=s=>JSON.parse(s.split("```json\n").at(-1).split("\n```")[0]);
 const previous=parse(docs[0]),variable=parse(docs[1]),S=10n**30n,oldS=10n**12n,T=10n**18n;
 const zero=n=>Array(n).fill(0),plus=(a,b)=>a.map((v,i)=>v+b[i]),sub=(a,b)=>a.map((v,i)=>v-b[i]);
 const assert=(b,m)=>{if(!b)throw Error(m)};
 let results=[],rootChecks=0,edgeChecks=0,prefixChecks=0,strictNewBlock=0,exactTies=0,dpChecks=0;
 for(const r of [14,20,32,50,64,100,128]) {
  const e=BigInt(r-1), old=previous.results.find(t=>t.r===r);
  let t=[{a:1,n:1n,d:1n,lo:0n,hi:0n},{a:r-1,n:1n,d:1n,lo:S,hi:S}];
  let pins=old?old.types.slice(1).map(x=>({a:x.capacity,n:x.deficitNumerator,d:x.deficitDenominator})):variable.results.filter(x=>x.r===r).map(x=>({a:r+x.g-1,n:x.upperNumerator,d:x.upperDenominator}));
  for(let p of pins){
   let n=BigInt(p.n),d=BigInt(p.d),lo=S,hi=2n*S,ok=x=>n*x**e<=d*S**e;
   assert(ok(lo),"bad input");while(ok(hi))hi*=2n;
   while(hi-lo>1n){let m=(hi+lo)/2n;if(ok(m))lo=m;else hi=m}
   assert(ok(lo)&&!ok(lo+1n),"bad root interval");rootChecks+=2;
   t.push({a:p.a,n,d,lo,hi:n*lo**e===d*S**e?lo:lo+1n});
  }
  let m=t.length, unit=i=>zero(m).map((_,j)=>+(i===j)),cap=c=>c.reduce((s,x,i)=>s+x*t[i].a,0);
  const lb=c=>c.reduce((s,x,i)=>s+BigInt(x)*(x>=0?t[i].lo:t[i].hi),0n);
  const ub=c=>c.reduce((s,x,i)=>s+BigInt(x)*(x>=0?t[i].hi:t[i].lo),0n);
  let best=1;for(let i=2;i<m;i++){let x=t[i],y=t[best];if(x.d*y.n*BigInt(y.a)**e>y.d*x.n*BigInt(x.a)**e)best=i}
  let A=t[best].a,W=t[best].lo;
  for(let i=1;i<m;i++){let x=t[i],y=t[best];assert(y.d*x.n*BigInt(x.a)**e>=x.d*y.n*BigInt(y.a)**e,"ratio failure")}
  const loss=c=>BigInt(cap(c))*W-BigInt(A)*lb(c);
  const less=(a,b)=>b===null||loss(a)<loss(b)||loss(a)===loss(b)&&cap(a)<cap(b);
  const dist=Array(A).fill(null),used=Array(A).fill(false);dist[0]=zero(m);
  for(let k=0;k<A;k++){
   let j=-1;for(let i=0;i<A;i++)if(!used[i]&&dist[i]&&(j<0||less(dist[i],dist[j])))j=i;
   assert(j>=0,"unreachable");used[j]=true;
   for(let i=0;i<m;i++){let v=(j+t[i].a)%A,c=plus(dist[j],unit(i));if(less(c,dist[v]))dist[v]=c}
  }
  assert(dist[0].every(x=>x===0),"zero potential");
  let minMargin=null,edgeTies=0;
  for(let u=0;u<A;u++){
   assert(cap(dist[u])%A===u,"residue mismatch");
   for(let i=0;i<m;i++){
    let v=(u+t[i].a)%A,c=sub(plus(dist[u],unit(i)),dist[v]),c0=cap(c);
    let diff=c.map((x,j)=>-A*x+(j===best?c0:0)),margin=lb(diff);
    assert(margin>=0n,`uncertified edge r=${r},u=${u},i=${i}`);
    edgeChecks++;if(margin===0n){edgeTies++;exactTies++;assert(ub(diff)===0n,"unresolved equality")}
    else if(minMargin===null||margin<minMargin)minMargin=margin;
   }
  }
  let threshold=Math.max(...dist.map(cap)),dp=[zero(m)],oldDp=[0n],oldUpper=[0n],improved=0,examples=[];
  for(let q=1;q<=Math.max(2000,threshold);q++){
   let c=null;for(let i=0;i<m;i++)if(t[i].a<=q){let z=plus(dp[q-t[i].a],unit(i));if(c===null||lb(z)>lb(c))c=z}
   for(let i=0;i<m;i++)if(t[i].a<=q){let z=plus(dp[q-t[i].a],unit(i));let margin=lb(sub(c,z));assert(margin>=0n,`uncertified DP r=${r},q=${q},i=${i}`);prefixChecks++}
   dp.push(c);
   if(q>=threshold){let v=dist[q%A].slice();v[best]+=(q-cap(v))/A;assert(cap(v)===q,"extension");assert(lb(sub(v,c))>=0n&&lb(sub(c,v))>=0n,"DP versus residue mismatch");dpChecks++}
   if(old){
    let b=0n,up=0n;for(let x of old.types)if(x.capacity<=q){let w=BigInt(x.score),y=oldDp[q-x.capacity]+w,z=oldUpper[q-x.capacity]+w+(w?1n:0n);if(y>b)b=y;if(z>up)up=z}oldDp.push(b);oldUpper.push(up);
    if(lb(c)*oldS>up*S){improved++;strictNewBlock++}
   }
   if(q>=r&&lb(c)>0n&&([r,2*r-3,2*r-2,2*r-1,2*r,2*r+1,2*r+2,2*r+3,2*r+4,3*r-3,3*r-2,3*r-1,100,1000].includes(q))){
    let v=lb(c),den=v**e,num=S**e;let prior=old&&oldDp[q]>0n?(oldDp[q]**e-oldS**e)*T/oldDp[q]**e:null;
    examples.push({k:q+1,counts:c,lower18:String((den-num)*T/den),priorLower18:prior===null?null:String(prior),strictOverOldReal:old?lb(c)*oldS>oldUpper[q]*S:null});
   }
  }
  results.push({r,types:t.map(x=>({capacity:x.a,deficitNumerator:String(x.n),deficitDenominator:String(x.d),lo:String(x.lo),hi:String(x.hi)})),bestCapacity:A,threshold,edgeTies,minPositiveEdgeMargin:String(minMargin),strictOverOldReal:old?improved:null,residueWitnesses:dist,examples});
 }
 return {scale:String(S),rootChecks,edgeChecks,prefixChecks,exactTies,dpChecks,strictNewBlock,results};
}
const fs=require("node:fs");
console.log(JSON.stringify(replay(process.argv.slice(2).map(p=>fs.readFileSync(p,"utf8"))),null,2));
```

## Executed receipt
```json
{
  "scale": "1000000000000000000000000000000",
  "rootChecks": 46,
  "edgeChecks": 2185,
  "prefixChecks": 72329,
  "exactTies": 960,
  "dpChecks": 10146,
  "strictNewBlock": 1987,
  "results": [
    {
      "r": 14,
      "types": [
        {
          "capacity": 1,
          "deficitNumerator": "1",
          "deficitDenominator": "1",
          "lo": "0",
          "hi": "0"
        },
        {
          "capacity": 13,
          "deficitNumerator": "1",
          "deficitDenominator": "1",
          "lo": "1000000000000000000000000000000",
          "hi": "1000000000000000000000000000000"
        },
        {
          "capacity": 14,
          "deficitNumerator": "48293981437016002908486746356563967194035943150",
          "deficitDenominator": "166680102383370240000000000000000000000000000000",
          "lo": "1099977758088119553715354467146",
          "hi": "1099977758088119553715354467147"
        },
        {
          "capacity": 15,
          "deficitNumerator": "27882812567410541194647970007160068402793587756550048",
          "deficitDenominator": "344649238497994142121984000000000000000000000000000000",
          "lo": "1213397607085018835695969148737",
          "hi": "1213397607085018835695969148738"
        },
        {
          "capacity": 16,
          "deficitNumerator": "17041558302545296557284886266749931084667787706691658272640",
          "deficitDenominator": "740533512646847684000786415616000000000000000000000000000000",
          "lo": "1336603900135899841433372311658",
          "hi": "1336603900135899841433372311659"
        },
        {
          "capacity": 17,
          "deficitNumerator": "11257115340204017955124944964238889786022394945572545257088",
          "deficitDenominator": "1648446623609512543951043690496000000000000000000000000000000",
          "lo": "1467534400235034179520969095906",
          "hi": "1467534400235034179520969095907"
        }
      ],
      "bestCapacity": 17,
      "threshold": 42,
      "edgeTies": 39,
      "minPositiveEdgeMargin": "131311519820306649953291562525",
      "strictOverOldReal": 1048,
      "residueWitnesses": [
        [
          0,
          0,
          0,
          0,
          0,
          0
        ],
        [
          1,
          0,
          0,
          0,
          0,
          0
        ],
        [
          2,
          0,
          0,
          0,
          0,
          0
        ],
        [
          3,
          0,
          0,
          0,
          0,
          0
        ],
        [
          4,
          0,
          0,
          0,
          0,
          0
        ],
        [
          0,
          3,
          0,
          0,
          0,
          0
        ],
        [
          0,
          2,
          1,
          0,
          0,
          0
        ],
        [
          0,
          2,
          0,
          1,
          0,
          0
        ],
        [
          0,
          2,
          0,
          0,
          1,
          0
        ],
        [
          0,
          2,
          0,
          0,
          0,
          0
        ],
        [
          0,
          1,
          1,
          0,
          0,
          0
        ],
        [
          0,
          1,
          0,
          1,
          0,
          0
        ],
        [
          0,
          1,
          0,
          0,
          1,
          0
        ],
        [
          0,
          1,
          0,
          0,
          0,
          0
        ],
        [
          0,
          0,
          1,
          0,
          0,
          0
        ],
        [
          0,
          0,
          0,
          1,
          0,
          0
        ],
        [
          0,
          0,
          0,
          0,
          1,
          0
        ]
      ],
      "examples": [
        {
          "k": 15,
          "counts": [
            0,
            0,
            1,
            0,
            0,
            0
          ],
          "lower18": "710259468608087929",
          "priorLower18": "710259468607678544",
          "strictOverOldReal": false
        },
        {
          "k": 26,
          "counts": [
            8,
            0,
            0,
            0,
            0,
            1
          ],
          "lower18": "993171076831377813",
          "priorLower18": "993171076831375745",
          "strictOverOldReal": false
        },
        {
          "k": 27,
          "counts": [
            0,
            2,
            0,
            0,
            0,
            0
          ],
          "lower18": "999877929687500000",
          "priorLower18": "993171076831375745",
          "strictOverOldReal": true
        },
        {
          "k": 28,
          "counts": [
            0,
            1,
            1,
            0,
            0,
            0
          ],
          "lower18": "999935254592900505",
          "priorLower18": "993171076831375745",
          "strictOverOldReal": true
        },
        {
          "k": 29,
          "counts": [
            0,
            1,
            0,
            1,
            0,
            0
          ],
          "lower18": "999967324117116797",
          "priorLower18": "999964631282789023",
          "strictOverOldReal": true
        },
        {
          "k": 30,
          "counts": [
            0,
            1,
            0,
            0,
            1,
            0
          ],
          "lower18": "999983841771862569",
          "priorLower18": "999981600729040358",
          "strictOverOldReal": true
        },
        {
          "k": 31,
          "counts": [
            0,
            1,
            0,
            0,
            0,
            1
          ],
          "lower18": "999992046135416465",
          "priorLower18": "999990627674107082",
          "strictOverOldReal": true
        },
        {
          "k": 32,
          "counts": [
            0,
            0,
            1,
            0,
            0,
            1
          ],
          "lower18": "999995253894531796",
          "priorLower18": "999995253894531793",
          "strictOverOldReal": false
        },
        {
          "k": 33,
          "counts": [
            0,
            0,
            0,
            1,
            0,
            1
          ],
          "lower18": "999997294269086641",
          "priorLower18": "999997294269086640",
          "strictOverOldReal": false
        },
        {
          "k": 40,
          "counts": [
            0,
            3,
            0,
            0,
            0,
            0
          ],
          "lower18": "999999372774525613",
          "priorLower18": "999999166391214767",
          "strictOverOldReal": true
        },
        {
          "k": 41,
          "counts": [
            0,
            2,
            1,
            0,
            0,
            0
          ],
          "lower18": "999999590420239185",
          "priorLower18": "999999166391214767",
          "strictOverOldReal": true
        },
        {
          "k": 42,
          "counts": [
            0,
            2,
            0,
            1,
            0,
            0
          ],
          "lower18": "999999743278676688",
          "priorLower18": "999999166391214767",
          "strictOverOldReal": true
        },
        {
          "k": 101,
          "counts": [
            0,
            0,
            0,
            1,
            0,
            5
          ],
          "lower18": "999999999999234871",
          "priorLower18": "999999999999234871",
          "strictOverOldReal": false
        },
        {
          "k": 1001,
          "counts": [
            0,
            0,
            1,
            0,
            0,
            58
          ],
          "lower18": "999999999999999999",
          "priorLower18": "999999999999999999",
          "strictOverOldReal": false
        }
      ]
    },
    {
      "r": 20,
      "types": [
        {
          "capacity": 1,
          "deficitNumerator": "1",
          "deficitDenominator": "1",
          "lo": "0",
          "hi": "0"
        },
        {
          "capacity": 19,
          "deficitNumerator": "1",
          "deficitDenominator": "1",
          "lo": "1000000000000000000000000000000",
          "hi": "1000000000000000000000000000000"
        },
        {
          "capacity": 20,
          "deficitNumerator": "522370064836342083419368630180619983803423344885912312520",
          "deficitDenominator": "2202009600000000000000000000000000000000000000000000000000",
          "lo": "1078664447098684686752545483663",
          "hi": "1078664447098684686752545483664"
        },
        {
          "capacity": 21,
          "deficitNumerator": "36340622291906185196534128320455742630086928618873392432390902621600",
          "deficitDenominator": "775627936381895764407110123826159026176000000000000000000000000000000",
          "lo": "1174792349498207640564069560375",
          "hi": "1174792349498207640564069560376"
        },
        {
          "capacity": 22,
          "deficitNumerator": "18934997500335349339247339937728305843456189934925646903416874856425385440",
          "deficitDenominator": "1978592963202085590291836779089567104867762176000000000000000000000000000000",
          "lo": "1277226610522602590128957253488",
          "hi": "1277226610522602590128957253489"
        },
        {
          "capacity": 23,
          "deficitNumerator": "9877321779106059873500431056180617761888249928648180087958833181919879680",
          "deficitDenominator": "4634731441075338416738293031299172154501758976000000000000000000000000000000",
          "lo": "1382290203420515697661635811575",
          "hi": "1382290203420515697661635811576"
        }
      ],
      "bestCapacity": 23,
      "threshold": 79,
      "edgeTies": 53,
      "minPositiveEdgeMargin": "60474633090917633259189894356",
      "strictOverOldReal": 939,
      "residueWitnesses": [
        [
          0,
          0,
          0,
          0,
          0,
          0
        ],
        [
          1,
          0,
          0,
          0,
          0,
          0
        ],
        [
          2,
          0,
          0,
          0,
          0,
          0
        ],
        [
          3,
          0,
          0,
          0,
          0,
          0
        ],
        [
          4,
          0,
          0,
          0,
          0,
          0
        ],
        [
          5,
          0,
          0,
          0,
          0,
          0
        ],
        [
          6,
          0,
          0,
          0,
          0,
          0
        ],
        [
          7,
          0,
          0,
          0,
          0,
          0
        ],
        [
          8,
          0,
          0,
          0,
          0,
          0
        ],
        [
          0,
          3,
          0,
          1,
          0,
          0
        ],
        [
          0,
          3,
          0,
          0,
          1,
          0
        ],
        [
          0,
          3,
          0,
          0,
          0,
          0
        ],
        [
          0,
          2,
          1,
          0,
          0,
          0
        ],
        [
          0,
          2,
          0,
          1,
          0,
          0
        ],
        [
          0,
          2,
          0,
          0,
          1,
          0
        ],
        [
          0,
          2,
          0,
          0,
          0,
          0
        ],
        [
          0,
          1,
          1,
          0,
          0,
          0
        ],
        [
          0,
          1,
          0,
          1,
          0,
          0
        ],
        [
          0,
          1,
          0,
          0,
          1,
          0
        ],
        [
          0,
          1,
          0,
          0,
          0,
          0
        ],
        [
          0,
          0,
          1,
          0,
          0,
          0
        ],
        [
          0,
          0,
          0,
          1,
          0,
          0
        ],
        [
          0,
          0,
          0,
          0,
          1,
          0
        ]
      ],
      "examples": [
        {
          "k": 21,
          "counts": [
            0,
            0,
            1,
            0,
            0,
            0
          ],
          "lower18": "762775755002910939",
          "priorLower18": "762775755000049936",
          "strictOverOldReal": false
        },
        {
          "k": 38,
          "counts": [
            14,
            0,
            0,
            0,
            0,
            1
          ],
          "lower18": "997868847007710472",
          "priorLower18": "997868847007695366",
          "strictOverOldReal": false
        },
        {
          "k": 39,
          "counts": [
            0,
            2,
            0,
            0,
            0,
            0
          ],
          "lower18": "999998092651367187",
          "priorLower18": "997868847007695366",
          "strictOverOldReal": true
        },
        {
          "k": 40,
          "counts": [
            0,
            1,
            1,
            0,
            0,
            0
          ],
          "lower18": "999999083575636025",
          "priorLower18": "997868847007695366",
          "strictOverOldReal": true
        },
        {
          "k": 41,
          "counts": [
            0,
            1,
            0,
            1,
            0,
            0
          ],
          "lower18": "999999611794338084",
          "priorLower18": "999999547530660629",
          "strictOverOldReal": true
        },
        {
          "k": 42,
          "counts": [
            0,
            1,
            0,
            0,
            1,
            0
          ],
          "lower18": "999999838087175921",
          "priorLower18": "999999802364702046",
          "strictOverOldReal": true
        },
        {
          "k": 43,
          "counts": [
            0,
            1,
            0,
            0,
            0,
            1
          ],
          "lower18": "999999931277117289",
          "priorLower18": "999999915071954467",
          "strictOverOldReal": true
        },
        {
          "k": 44,
          "counts": [
            0,
            0,
            1,
            0,
            0,
            1
          ],
          "lower18": "999999962929248059",
          "priorLower18": "999999962929248059",
          "strictOverOldReal": false
        },
        {
          "k": 45,
          "counts": [
            0,
            0,
            0,
            1,
            0,
            1
          ],
          "lower18": "999999982100134467",
          "priorLower18": "999999982100134467",
          "strictOverOldReal": false
        },
        {
          "k": 58,
          "counts": [
            0,
            3,
            0,
            0,
            0,
            0
          ],
          "lower18": "999999999139608402",
          "priorLower18": "999999995935148253",
          "strictOverOldReal": true
        },
        {
          "k": 59,
          "counts": [
            0,
            2,
            1,
            0,
            0,
            0
          ],
          "lower18": "999999999473843150",
          "priorLower18": "999999995935148253",
          "strictOverOldReal": true
        },
        {
          "k": 60,
          "counts": [
            0,
            2,
            0,
            1,
            0,
            0
          ],
          "lower18": "999999999706634645",
          "priorLower18": "999999995935148253",
          "strictOverOldReal": true
        },
        {
          "k": 101,
          "counts": [
            8,
            0,
            0,
            0,
            0,
            4
          ],
          "lower18": "999999999999992246",
          "priorLower18": "999999999999992246",
          "strictOverOldReal": false
        },
        {
          "k": 1001,
          "counts": [
            0,
            3,
            0,
            0,
            0,
            41
          ],
          "lower18": "999999999999999999",
          "priorLower18": "999999999999999999",
          "strictOverOldReal": true
        }
      ]
    },
    {
      "r": 32,
      "types": [
        {
          "capacity": 1,
          "deficitNumerator": "1",
          "deficitDenominator": "1",
          "lo": "0",
          "hi": "0"
        },
        {
          "capacity": 31,
          "deficitNumerator": "1",
          "deficitDenominator": "1",
          "lo": "1000000000000000000000000000000",
          "hi": "1000000000000000000000000000000"
        },
        {
          "capacity": 33,
          "deficitNumerator": "2104502740851947412300029011975780465383806169958504346734692578220163019451382961844995744320321031837928",
          "deficitDenominator": "90815131168080028163280463080543044318039389976490373964080729827487726436352000000000000000000000000000000",
          "lo": "1129125503073222776911753586068",
          "hi": "1129125503073222776911753586069"
        },
        {
          "capacity": 34,
          "deficitNumerator": "260036894487608682324213788662378499442918401015380825634324426811354518796089897996258892776188531092533166000",
          "deficitDenominator": "80005142709006375272412357720617395115750621970432000000000000000000000000000000000000000000000000000000000000000",
          "lo": "1202986461508742766990424125543",
          "hi": "1202986461508742766990424125544"
        },
        {
          "capacity": 35,
          "deficitNumerator": "4034758556891169460574945660951645424307845720462938551968498284529466983333007885926415395049977408425590600320",
          "deficitDenominator": "7094519885296747893145231430457983472548382816785184796042291264877668369766358712320000000000000000000000000000000",
          "lo": "1272567481331781588293976723548",
          "hi": "1272567481331781588293976723549"
        }
      ],
      "bestCapacity": 35,
      "threshold": 195,
      "edgeTies": 80,
      "minPositiveEdgeMargin": "149797851436840907129127951380",
      "strictOverOldReal": null,
      "residueWitnesses": [
        [
          0,
          0,
          0,
          0,
          0
        ],
        [
          1,
          0,
          0,
          0,
          0
        ],
        [
          2,
          0,
          0,
          0,
          0
        ],
        [
          3,
          0,
          0,
          0,
          0
        ],
        [
          4,
          0,
          0,
          0,
          0
        ],
        [
          5,
          0,
          0,
          0,
          0
        ],
        [
          6,
          0,
          0,
          0,
          0
        ],
        [
          7,
          0,
          0,
          0,
          0
        ],
        [
          8,
          0,
          0,
          0,
          0
        ],
        [
          9,
          0,
          0,
          0,
          0
        ],
        [
          10,
          0,
          0,
          0,
          0
        ],
        [
          11,
          0,
          0,
          0,
          0
        ],
        [
          12,
          0,
          0,
          0,
          0
        ],
        [
          13,
          0,
          0,
          0,
          0
        ],
        [
          14,
          0,
          0,
          0,
          0
        ],
        [
          15,
          0,
          0,
          0,
          0
        ],
        [
          16,
          0,
          0,
          0,
          0
        ],
        [
          0,
          4,
          0,
          2,
          0
        ],
        [
          0,
          4,
          0,
          1,
          0
        ],
        [
          0,
          4,
          0,
          0,
          0
        ],
        [
          0,
          3,
          0,
          3,
          0
        ],
        [
          0,
          3,
          0,
          2,
          0
        ],
        [
          0,
          3,
          0,
          1,
          0
        ],
        [
          0,
          3,
          0,
          0,
          0
        ],
        [
          0,
          2,
          0,
          3,
          0
        ],
        [
          0,
          2,
          0,
          2,
          0
        ],
        [
          0,
          2,
          0,
          1,
          0
        ],
        [
          0,
          2,
          0,
          0,
          0
        ],
        [
          0,
          1,
          0,
          3,
          0
        ],
        [
          0,
          1,
          0,
          2,
          0
        ],
        [
          0,
          1,
          0,
          1,
          0
        ],
        [
          0,
          1,
          0,
          0,
          0
        ],
        [
          0,
          0,
          0,
          3,
          0
        ],
        [
          0,
          0,
          0,
          2,
          0
        ],
        [
          0,
          0,
          0,
          1,
          0
        ]
      ],
      "examples": [
        {
          "k": 33,
          "counts": [
            1,
            1,
            0,
            0,
            0
          ],
          "lower18": "0",
          "priorLower18": null,
          "strictOverOldReal": null
        },
        {
          "k": 62,
          "counts": [
            26,
            0,
            0,
            0,
            1
          ],
          "lower18": "999431285186013344",
          "priorLower18": null,
          "strictOverOldReal": null
        },
        {
          "k": 63,
          "counts": [
            0,
            2,
            0,
            0,
            0
          ],
          "lower18": "999999999534338712",
          "priorLower18": null,
          "strictOverOldReal": null
        },
        {
          "k": 64,
          "counts": [
            1,
            2,
            0,
            0,
            0
          ],
          "lower18": "999999999534338712",
          "priorLower18": null,
          "strictOverOldReal": null
        },
        {
          "k": 65,
          "counts": [
            0,
            1,
            1,
            0,
            0
          ],
          "lower18": "999999999933048412",
          "priorLower18": null,
          "strictOverOldReal": null
        },
        {
          "k": 66,
          "counts": [
            0,
            1,
            0,
            1,
            0
          ],
          "lower18": "999999999976738735",
          "priorLower18": null,
          "strictOverOldReal": null
        },
        {
          "k": 67,
          "counts": [
            0,
            1,
            0,
            0,
            1
          ],
          "lower18": "999999999991128857",
          "priorLower18": null,
          "strictOverOldReal": null
        },
        {
          "k": 68,
          "counts": [
            0,
            0,
            1,
            1,
            0
          ],
          "lower18": "999999999996021048",
          "priorLower18": null,
          "strictOverOldReal": null
        },
        {
          "k": 69,
          "counts": [
            0,
            0,
            0,
            2,
            0
          ],
          "lower18": "999999999998486483",
          "priorLower18": null,
          "strictOverOldReal": null
        },
        {
          "k": 94,
          "counts": [
            0,
            3,
            0,
            0,
            0
          ],
          "lower18": "999999999999998381",
          "priorLower18": null,
          "strictOverOldReal": null
        },
        {
          "k": 95,
          "counts": [
            1,
            3,
            0,
            0,
            0
          ],
          "lower18": "999999999999998381",
          "priorLower18": null,
          "strictOverOldReal": null
        },
        {
          "k": 96,
          "counts": [
            0,
            2,
            1,
            0,
            0
          ],
          "lower18": "999999999999999561",
          "priorLower18": null,
          "strictOverOldReal": null
        },
        {
          "k": 101,
          "counts": [
            0,
            1,
            0,
            1,
            1
          ],
          "lower18": "999999999999999983",
          "priorLower18": null,
          "strictOverOldReal": null
        },
        {
          "k": 1001,
          "counts": [
            0,
            3,
            0,
            3,
            23
          ],
          "lower18": "999999999999999999",
          "priorLower18": null,
          "strictOverOldReal": null
        }
      ]
    },
    {
      "r": 50,
      "types": [
        {
          "capacity": 1,
          "deficitNumerator": "1",
          "deficitDenominator": "1",
          "lo": "0",
          "hi": "0"
        },
        {
          "capacity": 49,
          "deficitNumerator": "1",
          "deficitDenominator": "1",
          "lo": "1000000000000000000000000000000",
          "hi": "1000000000000000000000000000000"
        },
        {
          "capacity": 51,
          "deficitNumerator": "1425547424111748772807884626592737587422426600556779138928600350597507735416611301018060440012334451170035342769311766293015360056380708295818596209155382720",
          "deficitDenominator": "135301689820063639648327629582711046014115705638584782543450237530885166533442612455863405926544011293748840761239895811553230848000000000000000000000000000000",
          "lo": "1097371055691075679013848267471",
          "hi": "1097371055691075679013848267472"
        },
        {
          "capacity": 52,
          "deficitNumerator": "31189030125436245725849798593806055041834794323189109132095099249215234005762004122655901451148199745222649882565962078984060790561660810796571832040332032576608160",
          "deficitDenominator": "32820275249289103433825716508428099104030101012947087790781325870469398260247156927268918146397897944563801469191498043019520280212013056000000000000000000000000000000",
          "lo": "1152593944768159885644725618958",
          "hi": "1152593944768159885644725618959"
        },
        {
          "capacity": 53,
          "deficitNumerator": "480453598100961897251859323732572974590226143787997401095983136669982494848570947192189680810268488386608568562496066369628706711875958092623869760450042264743886720",
          "deficitDenominator": "4512637934749605619617531978830032616349650165633760030194856742403560698343638048792523600705992723460906137272476581681757325430123134976000000000000000000000000000000",
          "lo": "1205249953113797157854851382064",
          "hi": "1205249953113797157854851382065"
        }
      ],
      "bestCapacity": 53,
      "threshold": 401,
      "edgeTies": 120,
      "minPositiveEdgeMargin": "136044678766687524299834184087",
      "strictOverOldReal": null,
      "residueWitnesses": [
        [
          0,
          0,
          0,
          0,
          0
        ],
        [
          1,
          0,
          0,
          0,
          0
        ],
        [
          2,
          0,
          0,
          0,
          0
        ],
        [
          3,
          0,
          0,
          0,
          0
        ],
        [
          4,
          0,
          0,
          0,
          0
        ],
        [
          5,
          0,
          0,
          0,
          0
        ],
        [
          6,
          0,
          0,
          0,
          0
        ],
        [
          7,
          0,
          0,
          0,
          0
        ],
        [
          8,
          0,
          0,
          0,
          0
        ],
        [
          9,
          0,
          0,
          0,
          0
        ],
        [
          10,
          0,
          0,
          0,
          0
        ],
        [
          11,
          0,
          0,
          0,
          0
        ],
        [
          12,
          0,
          0,
          0,
          0
        ],
        [
          13,
          0,
          0,
          0,
          0
        ],
        [
          14,
          0,
          0,
          0,
          0
        ],
        [
          15,
          0,
          0,
          0,
          0
        ],
        [
          16,
          0,
          0,
          0,
          0
        ],
        [
          17,
          0,
          0,
          0,
          0
        ],
        [
          18,
          0,
          0,
          0,
          0
        ],
        [
          19,
          0,
          0,
          0,
          0
        ],
        [
          20,
          0,
          0,
          0,
          0
        ],
        [
          21,
          0,
          0,
          0,
          0
        ],
        [
          22,
          0,
          0,
          0,
          0
        ],
        [
          23,
          0,
          0,
          0,
          0
        ],
        [
          24,
          0,
          0,
          0,
          0
        ],
        [
          25,
          0,
          0,
          0,
          0
        ],
        [
          26,
          0,
          0,
          0,
          0
        ],
        [
          27,
          0,
          0,
          0,
          0
        ],
        [
          28,
          0,
          0,
          0,
          0
        ],
        [
          29,
          0,
          0,
          0,
          0
        ],
        [
          0,
          5,
          0,
          3,
          0
        ],
        [
          0,
          5,
          0,
          2,
          0
        ],
        [
          0,
          5,
          0,
          1,
          0
        ],
        [
          0,
          5,
          0,
          0,
          0
        ],
        [
          0,
          4,
          0,
          3,
          0
        ],
        [
          0,
          4,
          0,
          2,
          0
        ],
        [
          0,
          4,
          0,
          1,
          0
        ],
        [
          0,
          4,
          0,
          0,
          0
        ],
        [
          0,
          3,
          0,
          3,
          0
        ],
        [
          0,
          3,
          0,
          2,
          0
        ],
        [
          0,
          3,
          0,
          1,
          0
        ],
        [
          0,
          3,
          0,
          0,
          0
        ],
        [
          0,
          2,
          0,
          3,
          0
        ],
        [
          0,
          2,
          0,
          2,
          0
        ],
        [
          0,
          2,
          0,
          1,
          0
        ],
        [
          0,
          2,
          0,
          0,
          0
        ],
        [
          0,
          1,
          0,
          3,
          0
        ],
        [
          0,
          1,
          0,
          2,
          0
        ],
        [
          0,
          1,
          0,
          1,
          0
        ],
        [
          0,
          1,
          0,
          0,
          0
        ],
        [
          0,
          0,
          0,
          3,
          0
        ],
        [
          0,
          0,
          0,
          2,
          0
        ],
        [
          0,
          0,
          0,
          1,
          0
        ]
      ],
      "examples": [
        {
          "k": 51,
          "counts": [
            1,
            1,
            0,
            0,
            0
          ],
          "lower18": "0",
          "priorLower18": null,
          "strictOverOldReal": null
        },
        {
          "k": 98,
          "counts": [
            44,
            0,
            0,
            0,
            1
          ],
          "lower18": "999893531542958227",
          "priorLower18": null,
          "strictOverOldReal": null
        },
        {
          "k": 99,
          "counts": [
            0,
            2,
            0,
            0,
            0
          ],
          "lower18": "999999999999998223",
          "priorLower18": null,
          "strictOverOldReal": null
        },
        {
          "k": 100,
          "counts": [
            1,
            2,
            0,
            0,
            0
          ],
          "lower18": "999999999999998223",
          "priorLower18": null,
          "strictOverOldReal": null
        },
        {
          "k": 101,
          "counts": [
            0,
            1,
            1,
            0,
            0
          ],
          "lower18": "999999999999999827",
          "priorLower18": null,
          "strictOverOldReal": null
        },
        {
          "k": 102,
          "counts": [
            0,
            1,
            0,
            1,
            0
          ],
          "lower18": "999999999999999951",
          "priorLower18": null,
          "strictOverOldReal": null
        },
        {
          "k": 103,
          "counts": [
            0,
            1,
            0,
            0,
            1
          ],
          "lower18": "999999999999999985",
          "priorLower18": null,
          "strictOverOldReal": null
        },
        {
          "k": 104,
          "counts": [
            0,
            0,
            1,
            1,
            0
          ],
          "lower18": "999999999999999994",
          "priorLower18": null,
          "strictOverOldReal": null
        },
        {
          "k": 105,
          "counts": [
            0,
            0,
            0,
            2,
            0
          ],
          "lower18": "999999999999999998",
          "priorLower18": null,
          "strictOverOldReal": null
        },
        {
          "k": 148,
          "counts": [
            0,
            3,
            0,
            0,
            0
          ],
          "lower18": "999999999999999999",
          "priorLower18": null,
          "strictOverOldReal": null
        },
        {
          "k": 149,
          "counts": [
            1,
            3,
            0,
            0,
            0
          ],
          "lower18": "999999999999999999",
          "priorLower18": null,
          "strictOverOldReal": null
        },
        {
          "k": 150,
          "counts": [
            0,
            2,
            1,
            0,
            0
          ],
          "lower18": "999999999999999999",
          "priorLower18": null,
          "strictOverOldReal": null
        },
        {
          "k": 1001,
          "counts": [
            0,
            1,
            0,
            3,
            15
          ],
          "lower18": "999999999999999999",
          "priorLower18": null,
          "strictOverOldReal": null
        }
      ]
    },
    {
      "r": 64,
      "types": [
        {
          "capacity": 1,
          "deficitNumerator": "1",
          "deficitDenominator": "1",
          "lo": "0",
          "hi": "0"
        },
        {
          "capacity": 63,
          "deficitNumerator": "1",
          "deficitDenominator": "1",
          "lo": "1000000000000000000000000000000",
          "hi": "1000000000000000000000000000000"
        },
        {
          "capacity": 65,
          "deficitNumerator": "518946521389621327748502511433789564980272738629021798874763645642776105734829421794663823323731862938741043877245548691463119702867060279666899046910290343317580067801046677401771501646698514297520",
          "deficitDenominator": "76727172016007309262987209390379392736589153203975450365454360841424869951780620682462399218203077898203247713693953352925539793208656443924667464380795936986420729610240000000000000000000000000000000",
          "lo": "1082534364862246569158868760234",
          "hi": "1082534364862246569158868760235"
        },
        {
          "capacity": 66,
          "deficitNumerator": "636639033510796719872280956080062651818625763916493638976337734710027709079314078692193956388838644045864573919423457045491970386326689992819912690237893566357131530876745532663750096905688028089417446107600",
          "deficitDenominator": "1333762907137729533623228679127111354159430712938441548808941904673633083932409171108582520140189051804603454978682489121106817182745525164902214434291021399650378487902082307194880000000000000000000000000000000",
          "lo": "1129060536896142595116850021348",
          "hi": "1129060536896142595116850021349"
        },
        {
          "capacity": 67,
          "deficitNumerator": "9757457466620942568810399186460764265008672253282312317009376400381969154011924401316523837821981209559115223604751918043521049965328509367300049084379958356569389522966957541287924194137189943834280219863360",
          "deficitDenominator": "234083384603440348438726775574196239654816194252199036342973252072895736647565149981888200890108555630625958150866928336857155827543951250801328684899808488112956881558761402049495040000000000000000000000000000000",
          "lo": "1173611477118361521391613702015",
          "hi": "1173611477118361521391613702016"
        }
      ],
      "bestCapacity": 67,
      "threshold": 513,
      "edgeTies": 150,
      "minPositiveEdgeMargin": "114583819317113847418089988891",
      "strictOverOldReal": null,
      "residueWitnesses": [
        [
          0,
          0,
          0,
          0,
          0
        ],
        [
          1,
          0,
          0,
          0,
          0
        ],
        [
          2,
          0,
          0,
          0,
          0
        ],
        [
          3,
          0,
          0,
          0,
          0
        ],
        [
          4,
          0,
          0,
          0,
          0
        ],
        [
          5,
          0,
          0,
          0,
          0
        ],
        [
          6,
          0,
          0,
          0,
          0
        ],
        [
          7,
          0,
          0,
          0,
          0
        ],
        [
          8,
          0,
          0,
          0,
          0
        ],
        [
          9,
          0,
          0,
          0,
          0
        ],
        [
          10,
          0,
          0,
          0,
          0
        ],
        [
          11,
          0,
          0,
          0,
          0
        ],
        [
          12,
          0,
          0,
          0,
          0
        ],
        [
          13,
          0,
          0,
          0,
          0
        ],
        [
          14,
          0,
          0,
          0,
          0
        ],
        [
          15,
          0,
          0,
          0,
          0
        ],
        [
          16,
          0,
          0,
          0,
          0
        ],
        [
          17,
          0,
          0,
          0,
          0
        ],
        [
          18,
          0,
          0,
          0,
          0
        ],
        [
          19,
          0,
          0,
          0,
          0
        ],
        [
          20,
          0,
          0,
          0,
          0
        ],
        [
          21,
          0,
          0,
          0,
          0
        ],
        [
          22,
          0,
          0,
          0,
          0
        ],
        [
          23,
          0,
          0,
          0,
          0
        ],
        [
          24,
          0,
          0,
          0,
          0
        ],
        [
          25,
          0,
          0,
          0,
          0
        ],
        [
          26,
          0,
          0,
          0,
          0
        ],
        [
          27,
          0,
          0,
          0,
          0
        ],
        [
          28,
          0,
          0,
          0,
          0
        ],
        [
          29,
          0,
          0,
          0,
          0
        ],
        [
          30,
          0,
          0,
          0,
          0
        ],
        [
          31,
          0,
          0,
          0,
          0
        ],
        [
          32,
          0,
          0,
          0,
          0
        ],
        [
          33,
          0,
          0,
          0,
          0
        ],
        [
          34,
          0,
          0,
          0,
          0
        ],
        [
          35,
          0,
          0,
          0,
          0
        ],
        [
          36,
          0,
          0,
          0,
          0
        ],
        [
          37,
          0,
          0,
          0,
          0
        ],
        [
          38,
          0,
          0,
          0,
          0
        ],
        [
          39,
          0,
          0,
          0,
          0
        ],
        [
          40,
          0,
          0,
          0,
          0
        ],
        [
          0,
          6,
          0,
          2,
          0
        ],
        [
          0,
          6,
          0,
          1,
          0
        ],
        [
          0,
          6,
          0,
          0,
          0
        ],
        [
          0,
          5,
          0,
          3,
          0
        ],
        [
          0,
          5,
          0,
          2,
          0
        ],
        [
          0,
          5,
          0,
          1,
          0
        ],
        [
          0,
          5,
          0,
          0,
          0
        ],
        [
          0,
          4,
          0,
          3,
          0
        ],
        [
          0,
          4,
          0,
          2,
          0
        ],
        [
          0,
          4,
          0,
          1,
          0
        ],
        [
          0,
          4,
          0,
          0,
          0
        ],
        [
          0,
          3,
          0,
          3,
          0
        ],
        [
          0,
          3,
          0,
          2,
          0
        ],
        [
          0,
          3,
          0,
          1,
          0
        ],
        [
          0,
          3,
          0,
          0,
          0
        ],
        [
          0,
          2,
          0,
          3,
          0
        ],
        [
          0,
          2,
          0,
          2,
          0
        ],
        [
          0,
          2,
          0,
          1,
          0
        ],
        [
          0,
          2,
          0,
          0,
          0
        ],
        [
          0,
          1,
          0,
          3,
          0
        ],
        [
          0,
          1,
          0,
          2,
          0
        ],
        [
          0,
          1,
          0,
          1,
          0
        ],
        [
          0,
          1,
          0,
          0,
          0
        ],
        [
          0,
          0,
          0,
          3,
          0
        ],
        [
          0,
          0,
          0,
          2,
          0
        ],
        [
          0,
          0,
          0,
          1,
          0
        ]
      ],
      "examples": [
        {
          "k": 65,
          "counts": [
            1,
            1,
            0,
            0,
            0
          ],
          "lower18": "0",
          "priorLower18": null,
          "strictOverOldReal": null
        },
        {
          "k": 101,
          "counts": [
            33,
            0,
            0,
            0,
            1
          ],
          "lower18": "999958316317567131",
          "priorLower18": null,
          "strictOverOldReal": null
        },
        {
          "k": 126,
          "counts": [
            58,
            0,
            0,
            0,
            1
          ],
          "lower18": "999958316317567131",
          "priorLower18": null,
          "strictOverOldReal": null
        },
        {
          "k": 127,
          "counts": [
            0,
            2,
            0,
            0,
            0
          ],
          "lower18": "999999999999999999",
          "priorLower18": null,
          "strictOverOldReal": null
        },
        {
          "k": 128,
          "counts": [
            1,
            2,
            0,
            0,
            0
          ],
          "lower18": "999999999999999999",
          "priorLower18": null,
          "strictOverOldReal": null
        },
        {
          "k": 129,
          "counts": [
            0,
            1,
            1,
            0,
            0
          ],
          "lower18": "999999999999999999",
          "priorLower18": null,
          "strictOverOldReal": null
        },
        {
          "k": 130,
          "counts": [
            0,
            1,
            0,
            1,
            0
          ],
          "lower18": "999999999999999999",
          "priorLower18": null,
          "strictOverOldReal": null
        },
        {
          "k": 131,
          "counts": [
            0,
            1,
            0,
            0,
            1
          ],
          "lower18": "999999999999999999",
          "priorLower18": null,
          "strictOverOldReal": null
        },
        {
          "k": 132,
          "counts": [
            0,
            0,
            1,
            1,
            0
          ],
          "lower18": "999999999999999999",
          "priorLower18": null,
          "strictOverOldReal": null
        },
        {
          "k": 133,
          "counts": [
            0,
            0,
            0,
            2,
            0
          ],
          "lower18": "999999999999999999",
          "priorLower18": null,
          "strictOverOldReal": null
        },
        {
          "k": 190,
          "counts": [
            0,
            3,
            0,
            0,
            0
          ],
          "lower18": "999999999999999999",
          "priorLower18": null,
          "strictOverOldReal": null
        },
        {
          "k": 191,
          "counts": [
            1,
            3,
            0,
            0,
            0
          ],
          "lower18": "999999999999999999",
          "priorLower18": null,
          "strictOverOldReal": null
        },
        {
          "k": 192,
          "counts": [
            0,
            2,
            1,
            0,
            0
          ],
          "lower18": "999999999999999999",
          "priorLower18": null,
          "strictOverOldReal": null
        },
        {
          "k": 1001,
          "counts": [
            0,
            1,
            0,
            1,
            13
          ],
          "lower18": "999999999999999999",
          "priorLower18": null,
          "strictOverOldReal": null
        }
      ]
    },
    {
      "r": 100,
      "types": [
        {
          "capacity": 1,
          "deficitNumerator": "1",
          "deficitDenominator": "1",
          "lo": "0",
          "hi": "0"
        },
        {
          "capacity": 99,
          "deficitNumerator": "1",
          "deficitDenominator": "1",
          "lo": "1000000000000000000000000000000",
          "hi": "1000000000000000000000000000000"
        },
        {
          "capacity": 101,
          "deficitNumerator": "14659412957023835900285734412621126287989824775588998577947631675241756154757951134669121047326280549772698370797329618058366452940349202352305888444435486639831317451774125497058895641607024258978948045147408406430414280940558738689014686691038384363892981838270870276538691236196442394655729022161053281195920",
          "deficitDenominator": "4876000709059344616936508320111470677202357077574466363748875470565548096521605360270797643820768860569268822865928868352936060624077106883723500535577064215072809185852065481968001837578970811783765647825144129381455044936796068733181350723081434077104382736664537070303939030679552000000000000000000000000000000",
          "lo": "1060410975050923362200531430837",
          "hi": "1060410975050923362200531430838"
        },
        {
          "capacity": 102,
          "deficitNumerator": "565161777085002154205807305683847120306717710081373858581268734239603288080185624381640227896025412953539370724035779221960166490848453883424956299743834924520637591880715162394327256316580403960330304785926533379544264924747842138074522604372755491309439003206657871186445756742823524773690795973284791446234498139306049888",
          "deficitDenominator": "4154128629009848192146762058563067154045794312851749517560140952275962796800868409761961836409039626269177516222084403400654850376855569561930601444646372586817146138619643262111898657773306579736629136546341700009859797071490682019898960492725000332347715853236617173656746207613106255292956409856000000000000000000000000000000",
          "lo": "1094091408411125082061362224755",
          "hi": "1094091408411125082061362224756"
        },
        {
          "capacity": 103,
          "deficitNumerator": "8590190922580315398773650754951168138764457095860901195322461858511771823062549201956183650985693820978751228470249414627341231468505665952716035033569140803669002541327379110678254793653476070081377628431130960141296764912202793230700323111271248254325246025120171740034022247365826934126742690242567008557330814093853368320",
          "deficitDenominator": "1135336861763292486004917136284011722279079904458777643158496021903712214199521143962502803693568705675163422089203487632695763211263542013091695432660501625791946907564511847631361151043992533684063590898013126858860821995748376322633828605624576643685615430036229677585346774530478258102735181185024000000000000000000000000000000",
          "lo": "1126493017876192801053648063623",
          "hi": "1126493017876192801053648063624"
        }
      ],
      "bestCapacity": 103,
      "threshold": 1098,
      "edgeTies": 229,
      "minPositiveEdgeMargin": "131718861198802089460130369944",
      "strictOverOldReal": null,
      "residueWitnesses": [
        [
          0,
          0,
          0,
          0,
          0
        ],
        [
          1,
          0,
          0,
          0,
          0
        ],
        [
          2,
          0,
          0,
          0,
          0
        ],
        [
          3,
          0,
          0,
          0,
          0
        ],
        [
          4,
          0,
          0,
          0,
          0
        ],
        [
          5,
          0,
          0,
          0,
          0
        ],
        [
          6,
          0,
          0,
          0,
          0
        ],
        [
          7,
          0,
          0,
          0,
          0
        ],
        [
          8,
          0,
          0,
          0,
          0
        ],
        [
          9,
          0,
          0,
          0,
          0
        ],
        [
          10,
          0,
          0,
          0,
          0
        ],
        [
          11,
          0,
          0,
          0,
          0
        ],
        [
          12,
          0,
          0,
          0,
          0
        ],
        [
          13,
          0,
          0,
          0,
          0
        ],
        [
          14,
          0,
          0,
          0,
          0
        ],
        [
          15,
          0,
          0,
          0,
          0
        ],
        [
          16,
          0,
          0,
          0,
          0
        ],
        [
          17,
          0,
          0,
          0,
          0
        ],
        [
          18,
          0,
          0,
          0,
          0
        ],
        [
          19,
          0,
          0,
          0,
          0
        ],
        [
          20,
          0,
          0,
          0,
          0
        ],
        [
          21,
          0,
          0,
          0,
          0
        ],
        [
          22,
          0,
          0,
          0,
          0
        ],
        [
          23,
          0,
          0,
          0,
          0
        ],
        [
          24,
          0,
          0,
          0,
          0
        ],
        [
          25,
          0,
          0,
          0,
          0
        ],
        [
          26,
          0,
          0,
          0,
          0
        ],
        [
          27,
          0,
          0,
          0,
          0
        ],
        [
          28,
          0,
          0,
          0,
          0
        ],
        [
          29,
          0,
          0,
          0,
          0
        ],
        [
          30,
          0,
          0,
          0,
          0
        ],
        [
          31,
          0,
          0,
          0,
          0
        ],
        [
          32,
          0,
          0,
          0,
          0
        ],
        [
          33,
          0,
          0,
          0,
          0
        ],
        [
          34,
          0,
          0,
          0,
          0
        ],
        [
          35,
          0,
          0,
          0,
          0
        ],
        [
          36,
          0,
          0,
          0,
          0
        ],
        [
          37,
          0,
          0,
          0,
          0
        ],
        [
          38,
          0,
          0,
          0,
          0
        ],
        [
          39,
          0,
          0,
          0,
          0
        ],
        [
          40,
          0,
          0,
          0,
          0
        ],
        [
          41,
          0,
          0,
          0,
          0
        ],
        [
          42,
          0,
          0,
          0,
          0
        ],
        [
          43,
          0,
          0,
          0,
          0
        ],
        [
          44,
          0,
          0,
          0,
          0
        ],
        [
          45,
          0,
          0,
          0,
          0
        ],
        [
          46,
          0,
          0,
          0,
          0
        ],
        [
          47,
          0,
          0,
          0,
          0
        ],
        [
          48,
          0,
          0,
          0,
          0
        ],
        [
          49,
          0,
          0,
          0,
          0
        ],
        [
          50,
          0,
          0,
          0,
          0
        ],
        [
          51,
          0,
          0,
          0,
          0
        ],
        [
          52,
          0,
          0,
          0,
          0
        ],
        [
          53,
          0,
          0,
          0,
          0
        ],
        [
          54,
          0,
          0,
          0,
          0
        ],
        [
          55,
          0,
          0,
          0,
          0
        ],
        [
          56,
          0,
          0,
          0,
          0
        ],
        [
          57,
          0,
          0,
          0,
          0
        ],
        [
          58,
          0,
          0,
          0,
          0
        ],
        [
          59,
          0,
          0,
          0,
          0
        ],
        [
          60,
          0,
          0,
          0,
          0
        ],
        [
          61,
          0,
          0,
          0,
          0
        ],
        [
          62,
          0,
          0,
          0,
          0
        ],
        [
          63,
          0,
          0,
          0,
          0
        ],
        [
          64,
          0,
          0,
          0,
          0
        ],
        [
          65,
          0,
          0,
          0,
          0
        ],
        [
          66,
          0,
          0,
          0,
          0
        ],
        [
          67,
          0,
          0,
          0,
          0
        ],
        [
          0,
          8,
          0,
          3,
          0
        ],
        [
          0,
          8,
          0,
          2,
          0
        ],
        [
          0,
          8,
          0,
          1,
          0
        ],
        [
          0,
          8,
          0,
          0,
          0
        ],
        [
          0,
          7,
          0,
          3,
          0
        ],
        [
          0,
          7,
          0,
          2,
          0
        ],
        [
          0,
          7,
          0,
          1,
          0
        ],
        [
          0,
          7,
          0,
          0,
          0
        ],
        [
          0,
          6,
          0,
          3,
          0
        ],
        [
          0,
          6,
          0,
          2,
          0
        ],
        [
          0,
          6,
          0,
          1,
          0
        ],
        [
          0,
          6,
          0,
          0,
          0
        ],
        [
          0,
          5,
          0,
          3,
          0
        ],
        [
          0,
          5,
          0,
          2,
          0
        ],
        [
          0,
          5,
          0,
          1,
          0
        ],
        [
          0,
          5,
          0,
          0,
          0
        ],
        [
          0,
          4,
          0,
          3,
          0
        ],
        [
          0,
          4,
          0,
          2,
          0
        ],
        [
          0,
          4,
          0,
          1,
          0
        ],
        [
          0,
          4,
          0,
          0,
          0
        ],
        [
          0,
          3,
          0,
          3,
          0
        ],
        [
          0,
          3,
          0,
          2,
          0
        ],
        [
          0,
          3,
          0,
          1,
          0
        ],
        [
          0,
          3,
          0,
          0,
          0
        ],
        [
          0,
          2,
          0,
          3,
          0
        ],
        [
          0,
          2,
          0,
          2,
          0
        ],
        [
          0,
          2,
          0,
          1,
          0
        ],
        [
          0,
          2,
          0,
          0,
          0
        ],
        [
          0,
          1,
          0,
          3,
          0
        ],
        [
          0,
          1,
          0,
          2,
          0
        ],
        [
          0,
          1,
          0,
          1,
          0
        ],
        [
          0,
          1,
          0,
          0,
          0
        ],
        [
          0,
          0,
          0,
          3,
          0
        ],
        [
          0,
          0,
          0,
          2,
          0
        ],
        [
          0,
          0,
          0,
          1,
          0
        ]
      ],
      "examples": [
        {
          "k": 101,
          "counts": [
            1,
            1,
            0,
            0,
            0
          ],
          "lower18": "0",
          "priorLower18": null,
          "strictOverOldReal": null
        },
        {
          "k": 198,
          "counts": [
            94,
            0,
            0,
            0,
            1
          ],
          "lower18": "999992433795455880",
          "priorLower18": null,
          "strictOverOldReal": null
        },
        {
          "k": 199,
          "counts": [
            0,
            2,
            0,
            0,
            0
          ],
          "lower18": "999999999999999999",
          "priorLower18": null,
          "strictOverOldReal": null
        },
        {
          "k": 200,
          "counts": [
            1,
            2,
            0,
            0,
            0
          ],
          "lower18": "999999999999999999",
          "priorLower18": null,
          "strictOverOldReal": null
        },
        {
          "k": 201,
          "counts": [
            0,
            1,
            1,
            0,
            0
          ],
          "lower18": "999999999999999999",
          "priorLower18": null,
          "strictOverOldReal": null
        },
        {
          "k": 202,
          "counts": [
            0,
            1,
            0,
            1,
            0
          ],
          "lower18": "999999999999999999",
          "priorLower18": null,
          "strictOverOldReal": null
        },
        {
          "k": 203,
          "counts": [
            0,
            1,
            0,
            0,
            1
          ],
          "lower18": "999999999999999999",
          "priorLower18": null,
          "strictOverOldReal": null
        },
        {
          "k": 204,
          "counts": [
            0,
            0,
            1,
            1,
            0
          ],
          "lower18": "999999999999999999",
          "priorLower18": null,
          "strictOverOldReal": null
        },
        {
          "k": 205,
          "counts": [
            0,
            0,
            0,
            2,
            0
          ],
          "lower18": "999999999999999999",
          "priorLower18": null,
          "strictOverOldReal": null
        },
        {
          "k": 298,
          "counts": [
            0,
            3,
            0,
            0,
            0
          ],
          "lower18": "999999999999999999",
          "priorLower18": null,
          "strictOverOldReal": null
        },
        {
          "k": 299,
          "counts": [
            1,
            3,
            0,
            0,
            0
          ],
          "lower18": "999999999999999999",
          "priorLower18": null,
          "strictOverOldReal": null
        },
        {
          "k": 300,
          "counts": [
            0,
            2,
            1,
            0,
            0
          ],
          "lower18": "999999999999999999",
          "priorLower18": null,
          "strictOverOldReal": null
        },
        {
          "k": 1001,
          "counts": [
            0,
            7,
            0,
            2,
            1
          ],
          "lower18": "999999999999999999",
          "priorLower18": null,
          "strictOverOldReal": null
        }
      ]
    },
    {
      "r": 128,
      "types": [
        {
          "capacity": 1,
          "deficitNumerator": "1",
          "deficitDenominator": "1",
          "lo": "0",
          "hi": "0"
        },
        {
          "capacity": 127,
          "deficitNumerator": "1",
          "deficitDenominator": "1",
          "lo": "1000000000000000000000000000000",
          "hi": "1000000000000000000000000000000"
        },
        {
          "capacity": 129,
          "deficitNumerator": "494484327572766000151615260025104099755255153065215640342304821728411938173015791334203804085627205891333830519734318104757239512517510647408437744656870463101596598879569556364390813818299973438961847282988403473317652228098571087282676967220180923133266598887915370877539583085001958768062970539962982510746239759904752775826420852693683700188112712115323310018623611787624805638443488576294401435600",
          "deficitDenominator": "258608149700558983283101493366620313327078458597210388063204392666648934040743479744755188729175287329653770948739998806177829525157242489734655582652888242249758939910452674554035126351815730860573983693349633422075138314818553275566410665295872000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000",
          "lo": "1050522674145474862251048038015",
          "hi": "1050522674145474862251048038016"
        },
        {
          "capacity": 130,
          "deficitNumerator": "60022643611019660574004521368367202502523350914696316090756361482242762025236875701943537085355645873448709353480166415507822752180296395114340820809692041375858697111758829117474776288869278337458097938456028966123429045805938949372775049819134965386778633321892391603622973940486407688036987597306512459607102175652890064837258602139643892788571770629383842470604802806248470937041222048488120223121718092023758293280",
          "deficitDenominator": "887255166986737259265843166087026174428584880432812498941495344796044185834923746266815713098120477149927234937419595920108730714229552290685920697950391966173483946271070920951705458173013344807663004856629343895086065774958648821570986381466125848877631594561675837825944457136038669158566369443559572112143213002941223869885947630707967144869651892932348630902183159818322123909375952158720000000000000000000000000000000",
          "lo": "1078530786773614978413618543168",
          "hi": "1078530786773614978413618543169"
        },
        {
          "capacity": 131,
          "deficitNumerator": "908993238776862057862046005357472304735839171808678012850605159694116665549887347340573483827023661840484282352808962611547887939434982153631375092244042119027377827545918848611629657230830597066912012381280023181822262109742040802755355209344145124466518971131311267875566383784193321596666244520998282327102214681169209131884147850471660153167942722486802626749656171951019832560018186890783597278504098402263587328960",
          "deficitDenominator": "309998661590320065613514399055537142747212863433867531566395250858315237683849415580756682429067993510130377777293308181275573854986340933513874531532231310408558481754352025763284506422409410740979058870037745061667841941323639232515744955665945990306126330255026042923055181594090830613989570322113463663111809937949405434319573662959459532262392237129357512314775147171872299085143490366013440000000000000000000000000000000",
          "lo": "1105516802638484870772828506666",
          "hi": "1105516802638484870772828506667"
        }
      ],
      "bestCapacity": 131,
      "threshold": 1533,
      "edgeTies": 289,
      "minPositiveEdgeMargin": "133894675988399318240230956543",
      "strictOverOldReal": null,
      "residueWitnesses": [
        [
          0,
          0,
          0,
          0,
          0
        ],
        [
          1,
          0,
          0,
          0,
          0
        ],
        [
          2,
          0,
          0,
          0,
          0
        ],
        [
          3,
          0,
          0,
          0,
          0
        ],
        [
          4,
          0,
          0,
          0,
          0
        ],
        [
          5,
          0,
          0,
          0,
          0
        ],
        [
          6,
          0,
          0,
          0,
          0
        ],
        [
          7,
          0,
          0,
          0,
          0
        ],
        [
          8,
          0,
          0,
          0,
          0
        ],
        [
          9,
          0,
          0,
          0,
          0
        ],
        [
          10,
          0,
          0,
          0,
          0
        ],
        [
          11,
          0,
          0,
          0,
          0
        ],
        [
          12,
          0,
          0,
          0,
          0
        ],
        [
          13,
          0,
          0,
          0,
          0
        ],
        [
          14,
          0,
          0,
          0,
          0
        ],
        [
          15,
          0,
          0,
          0,
          0
        ],
        [
          16,
          0,
          0,
          0,
          0
        ],
        [
          17,
          0,
          0,
          0,
          0
        ],
        [
          18,
          0,
          0,
          0,
          0
        ],
        [
          19,
          0,
          0,
          0,
          0
        ],
        [
          20,
          0,
          0,
          0,
          0
        ],
        [
          21,
          0,
          0,
          0,
          0
        ],
        [
          22,
          0,
          0,
          0,
          0
        ],
        [
          23,
          0,
          0,
          0,
          0
        ],
        [
          24,
          0,
          0,
          0,
          0
        ],
        [
          25,
          0,
          0,
          0,
          0
        ],
        [
          26,
          0,
          0,
          0,
          0
        ],
        [
          27,
          0,
          0,
          0,
          0
        ],
        [
          28,
          0,
          0,
          0,
          0
        ],
        [
          29,
          0,
          0,
          0,
          0
        ],
        [
          30,
          0,
          0,
          0,
          0
        ],
        [
          31,
          0,
          0,
          0,
          0
        ],
        [
          32,
          0,
          0,
          0,
          0
        ],
        [
          33,
          0,
          0,
          0,
          0
        ],
        [
          34,
          0,
          0,
          0,
          0
        ],
        [
          35,
          0,
          0,
          0,
          0
        ],
        [
          36,
          0,
          0,
          0,
          0
        ],
        [
          37,
          0,
          0,
          0,
          0
        ],
        [
          38,
          0,
          0,
          0,
          0
        ],
        [
          39,
          0,
          0,
          0,
          0
        ],
        [
          40,
          0,
          0,
          0,
          0
        ],
        [
          41,
          0,
          0,
          0,
          0
        ],
        [
          42,
          0,
          0,
          0,
          0
        ],
        [
          43,
          0,
          0,
          0,
          0
        ],
        [
          44,
          0,
          0,
          0,
          0
        ],
        [
          45,
          0,
          0,
          0,
          0
        ],
        [
          46,
          0,
          0,
          0,
          0
        ],
        [
          47,
          0,
          0,
          0,
          0
        ],
        [
          48,
          0,
          0,
          0,
          0
        ],
        [
          49,
          0,
          0,
          0,
          0
        ],
        [
          50,
          0,
          0,
          0,
          0
        ],
        [
          51,
          0,
          0,
          0,
          0
        ],
        [
          52,
          0,
          0,
          0,
          0
        ],
        [
          53,
          0,
          0,
          0,
          0
        ],
        [
          54,
          0,
          0,
          0,
          0
        ],
        [
          55,
          0,
          0,
          0,
          0
        ],
        [
          56,
          0,
          0,
          0,
          0
        ],
        [
          57,
          0,
          0,
          0,
          0
        ],
        [
          58,
          0,
          0,
          0,
          0
        ],
        [
          59,
          0,
          0,
          0,
          0
        ],
        [
          60,
          0,
          0,
          0,
          0
        ],
        [
          61,
          0,
          0,
          0,
          0
        ],
        [
          62,
          0,
          0,
          0,
          0
        ],
        [
          63,
          0,
          0,
          0,
          0
        ],
        [
          64,
          0,
          0,
          0,
          0
        ],
        [
          65,
          0,
          0,
          0,
          0
        ],
        [
          66,
          0,
          0,
          0,
          0
        ],
        [
          67,
          0,
          0,
          0,
          0
        ],
        [
          68,
          0,
          0,
          0,
          0
        ],
        [
          69,
          0,
          0,
          0,
          0
        ],
        [
          70,
          0,
          0,
          0,
          0
        ],
        [
          71,
          0,
          0,
          0,
          0
        ],
        [
          72,
          0,
          0,
          0,
          0
        ],
        [
          73,
          0,
          0,
          0,
          0
        ],
        [
          74,
          0,
          0,
          0,
          0
        ],
        [
          75,
          0,
          0,
          0,
          0
        ],
        [
          76,
          0,
          0,
          0,
          0
        ],
        [
          77,
          0,
          0,
          0,
          0
        ],
        [
          78,
          0,
          0,
          0,
          0
        ],
        [
          79,
          0,
          0,
          0,
          0
        ],
        [
          80,
          0,
          0,
          0,
          0
        ],
        [
          81,
          0,
          0,
          0,
          0
        ],
        [
          82,
          0,
          0,
          0,
          0
        ],
        [
          83,
          0,
          0,
          0,
          0
        ],
        [
          84,
          0,
          0,
          0,
          0
        ],
        [
          85,
          0,
          0,
          0,
          0
        ],
        [
          86,
          0,
          0,
          0,
          0
        ],
        [
          87,
          0,
          0,
          0,
          0
        ],
        [
          88,
          0,
          0,
          0,
          0
        ],
        [
          89,
          0,
          0,
          0,
          0
        ],
        [
          0,
          10,
          0,
          1,
          0
        ],
        [
          0,
          10,
          0,
          0,
          0
        ],
        [
          0,
          9,
          0,
          3,
          0
        ],
        [
          0,
          9,
          0,
          2,
          0
        ],
        [
          0,
          9,
          0,
          1,
          0
        ],
        [
          0,
          9,
          0,
          0,
          0
        ],
        [
          0,
          8,
          0,
          3,
          0
        ],
        [
          0,
          8,
          0,
          2,
          0
        ],
        [
          0,
          8,
          0,
          1,
          0
        ],
        [
          0,
          8,
          0,
          0,
          0
        ],
        [
          0,
          7,
          0,
          3,
          0
        ],
        [
          0,
          7,
          0,
          2,
          0
        ],
        [
          0,
          7,
          0,
          1,
          0
        ],
        [
          0,
          7,
          0,
          0,
          0
        ],
        [
          0,
          6,
          0,
          3,
          0
        ],
        [
          0,
          6,
          0,
          2,
          0
        ],
        [
          0,
          6,
          0,
          1,
          0
        ],
        [
          0,
          6,
          0,
          0,
          0
        ],
        [
          0,
          5,
          0,
          3,
          0
        ],
        [
          0,
          5,
          0,
          2,
          0
        ],
        [
          0,
          5,
          0,
          1,
          0
        ],
        [
          0,
          5,
          0,
          0,
          0
        ],
        [
          0,
          4,
          0,
          3,
          0
        ],
        [
          0,
          4,
          0,
          2,
          0
        ],
        [
          0,
          4,
          0,
          1,
          0
        ],
        [
          0,
          4,
          0,
          0,
          0
        ],
        [
          0,
          3,
          0,
          3,
          0
        ],
        [
          0,
          3,
          0,
          2,
          0
        ],
        [
          0,
          3,
          0,
          1,
          0
        ],
        [
          0,
          3,
          0,
          0,
          0
        ],
        [
          0,
          2,
          0,
          3,
          0
        ],
        [
          0,
          2,
          0,
          2,
          0
        ],
        [
          0,
          2,
          0,
          1,
          0
        ],
        [
          0,
          2,
          0,
          0,
          0
        ],
        [
          0,
          1,
          0,
          3,
          0
        ],
        [
          0,
          1,
          0,
          2,
          0
        ],
        [
          0,
          1,
          0,
          1,
          0
        ],
        [
          0,
          1,
          0,
          0,
          0
        ],
        [
          0,
          0,
          0,
          3,
          0
        ],
        [
          0,
          0,
          0,
          2,
          0
        ],
        [
          0,
          0,
          0,
          1,
          0
        ]
      ],
      "examples": [
        {
          "k": 129,
          "counts": [
            1,
            1,
            0,
            0,
            0
          ],
          "lower18": "0",
          "priorLower18": null,
          "strictOverOldReal": null
        },
        {
          "k": 254,
          "counts": [
            122,
            0,
            0,
            0,
            1
          ],
          "lower18": "999997067751086041",
          "priorLower18": null,
          "strictOverOldReal": null
        },
        {
          "k": 255,
          "counts": [
            0,
            2,
            0,
            0,
            0
          ],
          "lower18": "999999999999999999",
          "priorLower18": null,
          "strictOverOldReal": null
        },
        {
          "k": 256,
          "counts": [
            1,
            2,
            0,
            0,
            0
          ],
          "lower18": "999999999999999999",
          "priorLower18": null,
          "strictOverOldReal": null
        },
        {
          "k": 257,
          "counts": [
            0,
            1,
            1,
            0,
            0
          ],
          "lower18": "999999999999999999",
          "priorLower18": null,
          "strictOverOldReal": null
        },
        {
          "k": 258,
          "counts": [
            0,
            1,
            0,
            1,
            0
          ],
          "lower18": "999999999999999999",
          "priorLower18": null,
          "strictOverOldReal": null
        },
        {
          "k": 259,
          "counts": [
            0,
            1,
            0,
            0,
            1
          ],
          "lower18": "999999999999999999",
          "priorLower18": null,
          "strictOverOldReal": null
        },
        {
          "k": 260,
          "counts": [
            0,
            0,
            1,
            1,
            0
          ],
          "lower18": "999999999999999999",
          "priorLower18": null,
          "strictOverOldReal": null
        },
        {
          "k": 261,
          "counts": [
            0,
            0,
            0,
            2,
            0
          ],
          "lower18": "999999999999999999",
          "priorLower18": null,
          "strictOverOldReal": null
        },
        {
          "k": 382,
          "counts": [
            0,
            3,
            0,
            0,
            0
          ],
          "lower18": "999999999999999999",
          "priorLower18": null,
          "strictOverOldReal": null
        },
        {
          "k": 383,
          "counts": [
            1,
            3,
            0,
            0,
            0
          ],
          "lower18": "999999999999999999",
          "priorLower18": null,
          "strictOverOldReal": null
        },
        {
          "k": 384,
          "counts": [
            0,
            2,
            1,
            0,
            0
          ],
          "lower18": "999999999999999999",
          "priorLower18": null,
          "strictOverOldReal": null
        },
        {
          "k": 1001,
          "counts": [
            83,
            0,
            0,
            0,
            7
          ],
          "lower18": "999999999999999999",
          "priorLower18": null,
          "strictOverOldReal": null
        }
      ]
    }
  ]
}
```
