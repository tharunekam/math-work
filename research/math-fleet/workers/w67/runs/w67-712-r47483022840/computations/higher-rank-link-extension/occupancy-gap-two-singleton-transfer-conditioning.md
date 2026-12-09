# Gap-two cross-subtree singleton-transfer blocker conditioning

Disjoint repeated-fibre lower strand; root IN_PROGRESS. Dependencies: full-partition probabilities `303f1479b8ceecc65ff5c379c0625134c7621a64`, selected-retention `cda5d6e14313e24ea3e4cf535736da94131a20fb`, dyadic global-conditioning `2614673f0fcc572cddbf670ad22ff7b7a2fe2131`.

For gap g=2 and a labelled rank child A with a singleton coordinate j and an empty final coordinate z=q-1, let c=A-e_j+e_z. This competitor is distinct and has exactly the same multiplicity type and weight as A. Conditional on A selected at priority y, c is nonblocking with probability F=1-y p_A. A parent b=A+e with sum e=2 contains c iff e_z>=1. In the prior tree grouped by first positive extension coordinate i and its exact increment d, for i<z only the d=1 subgroup contains an affected parent, namely A+e_i+e_z, exactly one labelled parent. Its type histogram is removed once from that subgroup and evaluated separately. The common core A+d e_i does not contain c. For i=z, the sole parent A+2e_z contains c and the common core A+e_z contains c. No other parents or cores contain it.

Condition on c blocking or nonblocking before evaluating the existing partition tree. In the blocking branch, affected leaf failure probabilities are one; the entire final-coordinate group fails. In the nonblocking branch, remove exactly one occurrence of A's type from the affected leaf competitor histogram (in addition to excluding A), or from the final-coordinate common core. Other factors unchanged. Average the two resulting lower bounds with probabilities 1-F and F; positive association as proved in the dyadic note ensures no worse exact real bound. For directed rounding take max with the original unconditioned tree bound pointwise. Each conditional average is a rigorous pointwise lower bound. It is also nondecreasing in y: both forced-branch bounds are nondecreasing in y, the blocking-branch bound is at least the nonblocking-branch bound, and the blocking probability yp_A is nondecreasing. Thus the same 32-bin left Riemann integral is valid. The previous independent-parent correction remains the same 16-bin upper Riemann sum. No double-counting: start from the original selected-retention numerator and subtract only positive certified differences. Equal-weight transfer is allowed at any rank with a singleton and empty fibre, and the general global-blocker theorem applies at all gaps; the explicit incidence compression here is specific to gap two.

The literal replay checks labelled incidence and common-core tests for small ranks and affected histogram counts on the large examples. It evaluates both conditional branches, with nonnegative fixed-point directed rounding at 10^30, using the same q,p and 24 occupancy types at each rank as the dyadic certificate. The unconditioned numerical replay must exactly match the dyadic numerator. An initial implementation split the unconditioned histogram too and failed that exact comparison due to changed directed rounding; the final version preserves the original unconditioned evaluation, splitting only the conditional branches. Prior selected-retention numerator and probability vectors are reused as pinned dependencies; no new Lean result or exact closed case.

## Literal executable replay (Node.js)

```js
function replay(input,old,prev){
 const S=10n**30n,P=10n**9n,D=32n,ceil=(a,b)=>(a+b-1n)/b;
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
 let incidenceChecks=0,groupChecks=0;
 for(let r=3;r<=9;r++)for(let q=2;q<=6;q++)for(let a of parts(r)){if(a.length>=q||!a.includes(1))continue;let A=[...a,...Array(q-a.length).fill(0)],c=A.slice();c[a.length-1]--;c[q-1]++;if(key(c)!==key(a))throw Error("type");let groups=new Map();for(let e of comps(2,q)){let i=e.findIndex(x=>x>0),d=e[i],b=A.map((v,j)=>v+e[j]),contains=c.every((v,j)=>v<=b[j]);if(contains!==(e[q-1]>0))throw Error("incidence");if(contains)add(groups,i+":"+d,1n);let F=A.slice();F[i]+=d;if(c.every((v,j)=>v<=F[j])!==(i===q-1))throw Error("core incidence");incidenceChecks++}for(let i=0;i<q;i++)for(let d=1;d<=2;d++){let n=groups.get(i+":"+d)||0n,want=i<q-1&&d===1||i===q-1&&d===2?1n:0n;if(n!==want)throw Error("affected group");groupChecks++}}
 const results=[];
 // Evaluate g=2 at both ranks; unchanged q,p, and 24 largest positive-mass types.
 for(let row of input.filter(x=>x[1]===2)){
  let [r,g,q]=row,lit=row[7],base=old.results.find(x=>x.r===r&&x.g===g),prior=prev.results.find(x=>x.r===r&&x.g===g),den=BigInt(q)**BigInt(r),rank=new Map(),cache=new Map();
  for(let a of parts(r)){if(a.length>q)continue;let t=key(a),w=weight(a,r);rank.set(t,{a,t,w,W:w*labels(a,q),p:BigInt(lit[t])*S/P})}
  if([...rank.values()].reduce((v,a)=>v+a.W,0n)!==den)throw Error("mass");
  function get(t){if(!cache.has(t))cache.set(t,children(parse(t),g));return cache.get(t)}
  const tested=[...rank.values()].filter(a=>a.p>0n).sort((a,b)=>a.W>b.W?-1:a.W<b.W?1:a.t<b.t?-1:1).slice(0,24);
  let delta=0n,types=0,subgroups=0,plainDelta=0n,strictEndpoints=0,eligible=0,strictTypes=0;
  for(let a of tested){
   let A=[...a.a,...Array(q-a.a.length).fill(0)],groups=[],all=new Map(),can=a.a.includes(1)&&a.a.length<q;if(can)eligible++;
   for(let i=0;i<q;i++){
    let B=core(A,i,1,r),sub=[];
    for(let d=1;d<=g;d++){let C=ext(A,i,d,g);if(!C.size)continue;let F=core(A,i,d,r),extra=new Map(F);for(let [t,n] of B){let m=(extra.get(t)||0n)-n;if(m<0n)throw Error("non-nested");if(m)extra.set(t,m);else extra.delete(t)}for(let [t,m] of C){add(all,t,m);let H=get(t);for(let [u,n] of F)if((H.get(u)||0n)<n+(u===a.t?1n:0n))throw Error("core mismatch")}let special=null;if(can&&i<q-1&&d===1){let b=A.slice();b[i]++;b[q-1]++;special=key(b);if((C.get(special)||0n)<1n||(get(special).get(a.t)||0n)<(F.get(a.t)||0n)+2n)throw Error('special child count')}sub.push({C,F,extra,special});subgroups++}
    if(sub.length)groups.push({i,B,sub});
   }
   if([...all.values()].reduce((x,y)=>x+y,0n)!==bin(q+g-1,g))throw Error("parent incidence");
   let oldSum=0n,newSum=0n,plainSum=0n;
   for(let j=0n;j<D;j++){
    const f=c=>c.w<a.w?S-c.p:c.w===a.w?S-c.p*j/D:S;
    function prob(H,skip,central,up,remove=false){let v=S;for(let [t,n0] of H){let c=rank.get(t);if(c.w>a.w)continue;let n=n0-(skip?.get(t)||0n)-(central&&t===a.t?1n:0n)-(remove&&t===a.t?1n:0n);if(n<0n)throw Error("negative histogram");let z=pow(f(c),n,up);v=up?ceil(v*z,S):v*z/S;if(!v)break}return v}
    let oldProd=S;for(let [t,m] of all)oldProd=ceil(oldProd*pow(S-prob(get(t),null,true,false),m,true),S);if(j%2n===0n)oldSum+=oldProd;
    let prod=S;
    for(let {B,sub} of groups){
     let subProd=S;
     for(let {C,F,extra} of sub){
      let leaf=S;for(let [t,m] of C){leaf=leaf*pow(S-prob(get(t),F,true,true),m,false)/S;if(!leaf)break}
      let E=prob(extra,null,false,true);subProd=subProd*(S-ceil(E*(S-leaf),S))/S;if(!subProd)break
     }
     let Q=prob(B,null,false,true);prod=prod*(S-ceil(Q*(S-subProd),S))/S;if(!prod)break
    }
    // Preserve original unconditioned evaluation exactly; split only in conditional branches.
    let inactive=S,active=S;
    if(can)for(let {i,B,sub} of groups){
     let subInactive=S,subActive=S;
     for(let {C,F,extra,special} of sub){
      let leaf=S;for(let [t,m] of C){let exponent=m-(t===special?1n:0n);leaf=leaf*pow(S-prob(get(t),F,true,true),exponent,false)/S;if(!leaf)break}
      let l1=leaf,l2=leaf;if(special!==null)l1=leaf*(S-prob(get(special),F,true,true,true))/S;
      let E=prob(extra,null,false,true);const nest=l=>S-ceil(E*(S-l),S);
      subInactive=subInactive*nest(l1)/S;subActive=subActive*nest(l2)/S;
     }
     let Q=prob(B,null,false,true),Qinactive=i===q-1?prob(B,null,false,true,true):Q;
     inactive=inactive*(S-ceil(Qinactive*(S-subInactive),S))/S;
     if(i!==q-1)active=active*(S-ceil(Q*(S-subActive),S))/S;
    }
    let conditioned=can?(f(a)*inactive+(S-f(a))*active)/S:prod;
    if(conditioned>prod)strictEndpoints++;
    plainSum+=prod;newSum+=conditioned>prod?conditioned:prod;
   }
   let U=ceil(a.p*ceil(oldSum,D/2n),S),L=a.p*(newSum/D)/S,gain=L>U?a.W*(L-U):0n;if(gain){delta+=gain;types++}let Lplain=a.p*(plainSum/D)/S;plainDelta+=Lplain>U?a.W*(Lplain-U):0n;if(L>Lplain)strictTypes++;
  }
  let upper=BigInt(base.upperNumerator)-delta,priorUpper=BigInt(prior.upperNumerator);if(BigInt(base.upperDenominator)!==den*S||BigInt(prior.upperDenominator)!==den*S||upper<0n)throw Error("denominator");
  let plainUpper=BigInt(base.upperNumerator)-plainDelta;if(plainUpper!==priorUpper)throw Error('unconditioned replay mismatch');results.push({r,g,q,conditioningSavingNumerator:String(plainUpper-upper),plainUpperNumerator:String(plainUpper),eligibleTypes:eligible,strictTypes,strictEndpoints,previous:prior.lower,lower:Number((den*S-upper)*P/(den*S)),upperNumerator:String(upper),upperDenominator:String(den*S),improvementNumerator:String(priorUpper-upper),additionalSavingNumerator:String(delta),testedTypes:tested.length,improvedTypes:types,subgroups});
 }
 return {scale:String(S),priorityBins:Number(D),incidenceChecks,groupChecks,checks,parentsChecked,containment,results};
}
const fs=require('node:fs');const [full,old,prev]=process.argv.slice(2).map(p=>fs.readFileSync(p,'utf8'));const receipt=s=>JSON.parse(s.split('\x60\x60\x60json\n')[1].split('\n\x60\x60\x60')[0]);const input=JSON.parse(full.split('\n').find(x=>x.startsWith('const input=')).slice(12,-1));console.log(JSON.stringify(replay(input,receipt(old),receipt(prev)),null,2));
```

## Executed receipt

```json
{
  "scale": "1000000000000000000000000000000",
  "priorityBins": 32,
  "incidenceChecks": 1928,
  "groupChecks": 1228,
  "checks": 1524,
  "parentsChecked": 1828,
  "containment": 2415,
  "results": [
    {
      "r": 14,
      "g": 2,
      "q": 48,
      "conditioningSavingNumerator": "58167073698900762187952440128792045738457781760",
      "plainUpperNumerator": "27937657486694206579829741359853743850636734293613728",
      "eligibleTypes": 24,
      "strictTypes": 24,
      "strictEndpoints": 554,
      "previous": 918938867,
      "lower": 918939036,
      "upperNumerator": "27937599319620507679067553407413615058590995835831968",
      "upperDenominator": "344649238497994142121984000000000000000000000000000000",
      "improvementNumerator": "58167073698900762187952440128792045738457781760",
      "additionalSavingNumerator": "29817102285060670811201844253121129432687553630720",
      "testedTypes": 24,
      "improvedTypes": 24,
      "subgroups": 2280
    },
    {
      "r": 20,
      "g": 2,
      "q": 88,
      "conditioningSavingNumerator": "9878447749707282020665842685713179909195727221218119782400000",
      "plainUpperNumerator": "36384647908766691447995375263332235276123506577571571386255947698400",
      "eligibleTypes": 24,
      "strictTypes": 24,
      "strictEndpoints": 327,
      "previous": 953090075,
      "lower": 953090088,
      "upperNumerator": "36384638030318941740713354597489549562943597381844350168136165298400",
      "upperDenominator": "775627936381895764407110123826159026176000000000000000000000000000000",
      "improvementNumerator": "9878447749707282020665842685713179909195727221218119782400000",
      "additionalSavingNumerator": "29716201117752572961377011411977188208710156536606848151818240000",
      "testedTypes": 24,
      "improvedTypes": 24,
      "subgroups": 4200
    }
  ]
}
```
