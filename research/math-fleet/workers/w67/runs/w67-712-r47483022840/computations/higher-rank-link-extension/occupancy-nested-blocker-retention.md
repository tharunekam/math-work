# Nested common-blocker conditioning for repeated fibres

Root IN_PROGRESS; disjoint lower strand. Dependencies: full partition probabilities at 303f1479b8ceecc65ff5c379c0625134c7621a64, selected retention at cda5d6e14313e24ea3e4cf535736da94131a20fb, one-level conditioning at c9ec42c84b003749b110206652ff7efb767193db.

For fixed selected a and priority y, each competitor is an independent Bernoulli blocker with nonblocking probability f_c. Partition parents in a rooted tree, and at each node factor any set of blockers common to all descendant parents, excluding those already factored at ancestors. If F is their joint nonblocking probability and the child nodes have failure lower bounds L_i conditional on ancestor and current common blockers being absent, the node has lower bound 1-F+F product_i L_i. At leaves use the failure probability 1-product f_c over remaining competitors. Proof by induction: if any common blocker fires, every descendant parent fails to choose a; conditional on their absence, all remaining blocker variables remain independent. Subtree failure events are increasing, so Harris gives the product of their probabilities. This proof does not require disjoint remaining competitor sets across subtrees. Collapsing a node to its children cannot improve this bound in exact arithmetic: product_i(1-F+F L_i) <= 1-F+F product_i L_i by positive association for a single Bernoulli variable. Thus every valid refinement is no worse than the one-level estimator if the original node is retained.

For occupancy a, every parent has unique first positive increment coordinate i and increment d>=1. The common child sets are the eligible rank children of a+e_i and a+d e_i, excluding a. They are nested by coordinatewise containment, and all these children occur in every descendant parent. Use first-coordinate groups including formerly empty fibres, and split by exact d. Each subtree uses the extra common blockers beyond the first core; leaf parent types use the remaining histogram, subtracting the central a and the full core. The previous last group (all occupied coordinates unchanged) had no common blockers; subdividing it is valid. Integrating over selected a's priority uses a left endpoint lower sum because the true failure probability increases with priority. Replay evaluates g=2 at ranks 14 and 20, unchanged probabilities, q, sixteen bins and 24 largest positive-selection mass types. It starts from the selected-retention upper numerator, NOT the already refined numerator, avoiding double counting. For each tested type subtract only max(0,new lower saving minus upward independent-parent saving). Unchanged certificate dependencies are not independently recomputed. All rounding directed at scale 10^30. The replay checks exact first-increment histograms against labelled enumeration and common-child multiplicities against parent histograms. No Lean verdict, global optimum, exact root or priority claim.

## Literal replay (Node.js)

Extract JS and pass pinned full-partition, selected-retention, common-blocker markdown files in that order. Inputs parsed, not executed.

```js
function replay(input,old,prev){
 const S=10n**30n,P=10n**9n,D=16n,ceil=(a,b)=>(a+b-1n)/b;
 const fac=[1n];for(let i=1;i<=50;i++)fac.push(fac[i-1]*BigInt(i));
 const bin=(n,k)=>{if(k<0||k>n)return 0n;let v=1n;for(let i=1;i<=k;i++)v=v*BigInt(n-i+1)/BigInt(i);return v};
 function* parts(n,max=n,a=[]){if(!n){yield a;return}for(let i=Math.min(n,max);i>=1;i--)yield*parts(n-i,i,[...a,i])}
 function* comps(n,q,a=[]){if(!q){if(!n)yield a;return}if(q===1){yield [...a,n];return}for(let i=0;i<=n;i++)yield*comps(n-i,q-1,[...a,i])}
 const key=a=>a.filter(x=>x>0).sort((a,b)=>b-a).join(",");
 const parse=t=>t?t.split(",").map(Number):[];
 function hist(a){let m=new Map();for(let v of a)m.set(v,(m.get(v)||0)+1);return [...m]}
 const add=(m,t,n)=>m.set(t,(m.get(t)||0n)+n);
 const weight=(a,r)=>fac[r]/a.reduce((x,v)=>x*fac[v],1n);
 function labels(a,q){let z=1n;for(let i=0;i<a.length;i++)z*=BigInt(q-i);for(let [,m] of hist(a))z/=fac[m];return z}
 function children(b,g){let H=hist(b),C=new Map();function walk(i,rem,ways,a){if(i===H.length){if(!rem)add(C,key(a),ways);return}let [v,m]=H[i];function group(d,left,rr,w,tail){if(d>Math.min(v,rr)||!rr||!left){walk(i+1,rr,w,[...a,...tail,...Array(left).fill(v)]);return}for(let j=0;j<=Math.min(left,Math.floor(rr/d));j++)group(d+1,left-j,rr-j*d,w*bin(left,j),[...tail,...Array(j).fill(v-d)])}group(1,m,rem,ways,[])}walk(0,g,1n,[]);return C}
 // Exact first positive coordinate i and increment d; only later coordinates may increase.
 function ext(A,i,d,g){let H=hist(A.slice(i+1)),C=new Map();function walk(j,rem,ways,b){if(j===H.length){if(!rem)add(C,key(b),ways);return}let [v,m]=H[j];function group(e,left,rr,w,t){if(e>rr||!rr||!left){walk(j+1,rr,w,[...b,...t,...(v?Array(left).fill(v):[])]);return}for(let h=0;h<=Math.min(left,Math.floor(rr/e));h++)group(e+1,left-h,rr-h*e,w*bin(left,h),[...t,...Array(h).fill(v+e)])}group(1,m,rem,ways,[])}walk(0,g-d,1n,[...A.slice(0,i),A[i]+d]);return C}
 function core(A,i,d,r){let b=A.slice();b[i]+=d;let C=children(b.filter(x=>x),d),t=key(A);C.set(t,C.get(t)-1n);let W=weight(A,r);for(let [u,n] of C)if(!n||weight(parse(u),r)>W)C.delete(u);return C}
 const equal=(x,y)=>x.size===y.size&&[...x].every(([t,n])=>y.get(t)===n);
 let checks=0,parentsChecked=0,containment=0;
 for(let r=3;r<=7;r++)for(let g=1;g<=3;g++)for(let q=1;q<=4;q++)for(let a of parts(r)){if(a.length>q)continue;let A=[...a,...Array(q-a.length).fill(0)],by=new Map();for(let e of comps(g,q)){let i=e.findIndex(x=>x>0),d=e[i],b=A.map((v,j)=>v+e[j]),tag=i+":"+d;if(!by.has(tag))by.set(tag,new Map());add(by.get(tag),key(b),1n);parentsChecked++;let c=core(A,i,d,r),h=children(b.filter(x=>x),g);for(let [t,n] of c){if((h.get(t)||0n)<n+(t===key(A)?1n:0n))throw Error("core containment");containment++}}for(let i=0;i<q;i++)for(let d=1;d<=g;d++){if(!equal(ext(A,i,d,g),by.get(i+":"+d)||new Map()))throw Error("extension histogram");checks++}}
 function pow(a,n,up){if(n<0n)throw Error("negative exponent");let v=S;const mul=(x,y)=>up?ceil(x*y,S):x*y/S;while(n){if(n&1n)v=mul(v,a);n>>=1n;if(n)a=mul(a,a)}return v}
 const results=[];
 // Evaluate g=2 at both ranks; unchanged q,p, and 24 largest positive-mass types.
 for(let row of input.filter(x=>x[1]===2)){
  let [r,g,q]=row,lit=row[7],base=old.results.find(x=>x.r===r&&x.g===g),prior=prev.results.find(x=>x.r===r&&x.g===g),den=BigInt(q)**BigInt(r),rank=new Map(),cache=new Map();
  for(let a of parts(r)){if(a.length>q)continue;let t=key(a),w=weight(a,r);rank.set(t,{a,t,w,W:w*labels(a,q),p:BigInt(lit[t])*S/P})}
  if([...rank.values()].reduce((v,a)=>v+a.W,0n)!==den)throw Error("mass");
  function get(t){if(!cache.has(t))cache.set(t,children(parse(t),g));return cache.get(t)}
  const tested=[...rank.values()].filter(a=>a.p>0n).sort((a,b)=>a.W>b.W?-1:a.W<b.W?1:a.t<b.t?-1:1).slice(0,24);
  let delta=0n,types=0,subgroups=0;
  for(let a of tested){
   let A=[...a.a,...Array(q-a.a.length).fill(0)],groups=[],all=new Map();
   for(let i=0;i<q;i++){
    let B=core(A,i,1,r),sub=[];
    for(let d=1;d<=g;d++){let C=ext(A,i,d,g);if(!C.size)continue;let F=core(A,i,d,r),extra=new Map(F);for(let [t,n] of B){let m=(extra.get(t)||0n)-n;if(m<0n)throw Error("non-nested");if(m)extra.set(t,m);else extra.delete(t)}for(let [t,m] of C){add(all,t,m);let H=get(t);for(let [u,n] of F)if((H.get(u)||0n)<n+(u===a.t?1n:0n))throw Error("core mismatch")}sub.push({C,F,extra});subgroups++}
    if(sub.length)groups.push({B,sub});
   }
   if([...all.values()].reduce((x,y)=>x+y,0n)!==bin(q+g-1,g))throw Error("parent incidence");
   let oldSum=0n,newSum=0n;
   for(let j=0n;j<D;j++){
    const f=c=>c.w<a.w?S-c.p:c.w===a.w?S-c.p*j/D:S;
    function prob(H,skip,central,up){let v=S;for(let [t,n0] of H){let c=rank.get(t);if(c.w>a.w)continue;let n=n0-(skip?.get(t)||0n)-(central&&t===a.t?1n:0n);if(n<0n)throw Error("negative histogram");let z=pow(f(c),n,up);v=up?ceil(v*z,S):v*z/S;if(!v)break}return v}
    let oldProd=S;for(let [t,m] of all)oldProd=ceil(oldProd*pow(S-prob(get(t),null,true,false),m,true),S);oldSum+=oldProd;
    let prod=S;
    for(let {B,sub} of groups){
     let subProd=S;
     for(let {C,F,extra} of sub){
      let leaf=S;for(let [t,m] of C){leaf=leaf*pow(S-prob(get(t),F,true,true),m,false)/S;if(!leaf)break}
      let E=prob(extra,null,false,true);subProd=subProd*(S-ceil(E*(S-leaf),S))/S;if(!subProd)break
     }
     let Q=prob(B,null,false,true);prod=prod*(S-ceil(Q*(S-subProd),S))/S;if(!prod)break
    }
    newSum+=prod;
   }
   let U=ceil(a.p*ceil(oldSum,D),S),L=a.p*(newSum/D)/S,gain=L>U?a.W*(L-U):0n;if(gain){delta+=gain;types++}
  }
  let upper=BigInt(base.upperNumerator)-delta,priorUpper=BigInt(prior.upperNumerator);if(BigInt(base.upperDenominator)!==den*S||BigInt(prior.upperDenominator)!==den*S||upper<0n)throw Error("denominator");
  results.push({r,g,q,previous:prior.lower,lower:Number((den*S-upper)*P/(den*S)),upperNumerator:String(upper),upperDenominator:String(den*S),improvementNumerator:String(priorUpper-upper),additionalSavingNumerator:String(delta),testedTypes:tested.length,improvedTypes:types,subgroups});
 }
 return {scale:String(S),priorityBins:Number(D),checks,parentsChecked,containment,results};
}
const fs=require("node:fs");const [full,old,common]=process.argv.slice(2).map(p=>fs.readFileSync(p,"utf8"));const receipt=s=>JSON.parse(s.split("\x60\x60\x60json\n")[1].split("\n\x60\x60\x60")[0]);const input=JSON.parse(full.split("\n").find(x=>x.startsWith("const input=")).slice(12,-1));console.log(JSON.stringify(replay(input,receipt(old),receipt(common)),null,2));
```

## Executed receipt

```json
{
  "scale": "1000000000000000000000000000000",
  "priorityBins": 16,
  "checks": 1524,
  "parentsChecked": 1828,
  "containment": 2415,
  "results": [
    {
      "r": 14,
      "g": 2,
      "q": 48,
      "previous": 918858540,
      "lower": 918882099,
      "upperNumerator": "27957222645411268876321880015240218760921854130344608",
      "upperDenominator": "344649238497994142121984000000000000000000000000000000",
      "improvementNumerator": "8119510749618898318757022349664460274873062873600",
      "additionalSavingNumerator": "10193776494299473556875236426517427101829259118080",
      "testedTypes": 24,
      "improvedTypes": 24,
      "subgroups": 2280
    },
    {
      "r": 20,
      "g": 2,
      "q": 88,
      "previous": 953052592,
      "lower": 953057671,
      "upperNumerator": "36409781587726754221019856194973388332573220923216757085727492018400",
      "upperDenominator": "775627936381895764407110123826159026176000000000000000000000000000000",
      "improvementNumerator": "3939349070445409382282411518448768403367207556353668517662720000",
      "additionalSavingNumerator": "4572643709940092654875413928138418579086615164199930560491520000",
      "testedTypes": 24,
      "improvedTypes": 24,
      "subgroups": 4200
    }
  ]
}
```
