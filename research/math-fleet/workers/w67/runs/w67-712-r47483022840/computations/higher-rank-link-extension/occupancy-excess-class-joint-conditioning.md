# All-rank excess-vector blocker equivalence and gap-two joint transfer conditioning

Disjoint repeated-fibre lower construction, root IN_PROGRESS. Immutable dependencies: full-partition selection 303f1479b8ceecc65ff5c379c0625134c7621a64; selected retention cda5d6e14313e24ea3e4cf535736da94131a20fb; dyadic tree 2614673f0fcc572cddbf670ad22ff7b7a2fe2131; single transfer 8158c2523661b0d60f980da21acf20653b127b8c.

**All-rank equivalence.** Fix a labelled rank-r central occupancy A and parent A+e, with e nonnegative of total g=k-r. Every distinct rank-r competing child c has positive excess u=(c-A)_+, nonzero, and negative excess v=(A-c)_+, disjointly supported with |u|=|v|. The parent contains c iff u<=e coordinatewise. Hence competitors with the same u have exactly the same parent incidence; those with |u|>g have none. Conversely for q>=2 and distinct u,u' of positive total at most g, choose the one with a coordinate strictly smaller than the other, extend it to total g by increasing a different coordinate, and obtain a parent containing that excess but not the other. Thus u exactly parametrizes incidence classes. The number of children in the class is the coefficient [X^|u|] of product over i with u_i=0 of (1+X+...+X^A_i), because c=A+u-v with 0<=v_i<=A_i and sum v=|u|, and this parametrization is bijective.

Given A initially selected at priority y, each competing child blocks independently with probability b_c=p_c when cheaper, y p_c when equal weight, and 0 when dearer. Within one class, only the OR of those independent blockers can affect any parent's choice of A. Replace the entire class by one independent Boolean blocker with nonblocking probability F_u=product_(c in class)(1-b_c). Different classes remain independent. Every parent's success and failure event is exactly preserved, jointly. This is an exact compression of the selected-retention probability, valid for all k>r>2, arbitrary fibre probabilities and weights. The same argument holds for any finite child-parent incidence system after grouping competitors with identical incidence sets. It can be used with the earlier conditional tree estimator, including global conditioning on classes crossing subtrees; no approximation is made in merging the classes.

**Numerical application.** Let z be the final empty coordinate and h the number of singleton coordinates j of A. For each such j, A-e_j+e_z is distinct, same type and weight, and has excess e_z. The class of *eligible* competing children with excess e_z consists precisely of these h transfers for multinomial occupancy weight: deleting one unit from a coordinate of multiplicity a_j multiplies the weight by a_j, so a_j>1 is strictly dearer. Consequently its nonblocking probability is exactly (1-y p_A)^h. For gap two, in the previous first-increment tree all h competitors occur simultaneously in the same affected leaves/cores already identified by the single-transfer note. In the nonblocking branch remove h occurrences of A's type instead of one; in the blocking branch affected leaves fail. Average branch lower bounds using F=(1-y p_A)^h. Both forced-branch bounds increase with y and blocking-branch bound is at least nonblocking-branch bound in real arithmetic. Thus the average is nondecreasing and the same 32-bin left Riemann sum is valid. Directed fixed-point arithmetic uses upward rounding of F when inactive<=active and downward rounding otherwise to give a lower average; each branch is already a lower bound. Take max with the unconditioned tree bound pointwise. Subtract only positive savings from the original selected-retention numerator, avoiding double counting. The previous literal single-transfer replay is executed unchanged and must match its complete stored receipt. The new replay independently verifies the dyadic baseline and improves both single-transfer bounds.

The exact class coefficient, distinct incidence signatures, and simultaneous singleton-transfer incidence were independently checked on labelled small occupancies (gap 3, all r=3..7 and q=2..4), and the earlier gap-two incidence/containment checks are repeated. Numerical certificates retain the same q,p, 24 types and 32 priority bins. Prior selected-retention numerator is a pinned dependency. No Lean formalization, exact closed case, global optimum, explicit large cover or literature priority verdict.

## Literal executable replay (Node.js)

The four inputs are the four Markdown notes named above, in order: single transfer, full partition, selected retention, dyadic tree. The single-transfer replay is obtained from its pinned Markdown; the four exact replacements are listed below. Run as `node replay.js single.md full.md selected.md dyadic.md` after extracting this code block.

```js
function classChecks(){
 function* comps(n,q,a=[]){if(q===1){yield [...a,n];return}for(let i=0;i<=n;i++)yield*comps(n-i,q-1,[...a,i])}
 let central=0,classes=0,children=0,incidence=0,distinctClassPairs=0,singletonTransfers=0;
 for(let r=3;r<=7;r++)for(let q=2;q<=4;q++)for(let A of comps(r,q)){
  central++;const all=[...comps(r,q)],extensions=[...comps(3,q)],groups=new Map();
  for(const c of all){const u=c.map((v,i)=>Math.max(0,v-A[i])),d=u.reduce((x,y)=>x+y,0);if(!d||d>3)continue;children++;let k=u.join(',');if(!groups.has(k))groups.set(k,{u,count:0});groups.get(k).count++;
   for(let e of extensions){if(c.every((v,i)=>v<=A[i]+e[i])!==u.every((v,i)=>v<=e[i]))throw Error('incidence');incidence++}
  }
  const signatures=new Set();
  for(let {u,count} of groups.values()){classes++;let d=u.reduce((x,y)=>x+y,0),dp=Array(d+1).fill(0);dp[0]=1;for(let i=0;i<q;i++)if(!u[i]){let next=Array(d+1).fill(0);for(let j=0;j<=d;j++)for(let v=0;v<=Math.min(A[i],d-j);v++)next[j+v]+=dp[j];dp=next}if(dp[d]!==count)throw Error('class coefficient');let sig=extensions.map(e=>u.every((v,i)=>v<=e[i])?'1':'0').join('');if(signatures.has(sig))throw Error('incidence equivalence');signatures.add(sig)}
  distinctClassPairs+=groups.size*(groups.size-1)/2;
  for(let z=0;z<q;z++)if(!A[z]){let h=A.filter(v=>v===1).length,u=A.map((_,i)=>Number(i===z));let targets=new Set();for(let j=0;j<q;j++)if(A[j]===1){let c=A.slice();c[j]--;c[z]++;targets.add(c.join(','));singletonTransfers++;if(c.filter(v=>v>0).sort().join(',')!==A.filter(v=>v>0).sort().join(','))throw Error('type');if(c.map((v,i)=>Math.max(v-A[i],0)).join(',')!==u.join(','))throw Error('transfer class')}if(targets.size!==h)throw Error('transfer distinctness')}
 }
 return {central,classes,children,incidence,distinctClassPairs,singletonTransfers}
}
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
   let A=[...a.a,...Array(q-a.a.length).fill(0)],groups=[],all=new Map(),can=a.a.includes(1)&&a.a.length<q;if(can)eligible++; const h=can?BigInt(a.a.filter(v=>v===1).length):0n;
   for(let i=0;i<q;i++){
    let B=core(A,i,1,r),sub=[];
    for(let d=1;d<=g;d++){let C=ext(A,i,d,g);if(!C.size)continue;let F=core(A,i,d,r),extra=new Map(F);for(let [t,n] of B){let m=(extra.get(t)||0n)-n;if(m<0n)throw Error("non-nested");if(m)extra.set(t,m);else extra.delete(t)}for(let [t,m] of C){add(all,t,m);let H=get(t);for(let [u,n] of F)if((H.get(u)||0n)<n+(u===a.t?1n:0n))throw Error("core mismatch")}let special=null;if(can&&i<q-1&&d===1){let b=A.slice();b[i]++;b[q-1]++;special=key(b);if((C.get(special)||0n)<1n||(get(special).get(a.t)||0n)<(F.get(a.t)||0n)+1n+h)throw Error('special child count')}sub.push({C,F,extra,special});subgroups++}
    if(sub.length)groups.push({i,B,sub});
   }
   if([...all.values()].reduce((x,y)=>x+y,0n)!==bin(q+g-1,g))throw Error("parent incidence");
   let oldSum=0n,newSum=0n,plainSum=0n;
   for(let j=0n;j<D;j++){
    const f=c=>c.w<a.w?S-c.p:c.w===a.w?S-c.p*j/D:S;
    function prob(H,skip,central,up,remove=false){let v=S;for(let [t,n0] of H){let c=rank.get(t);if(c.w>a.w)continue;let n=n0-(skip?.get(t)||0n)-(central&&t===a.t?1n:0n)-(remove&&t===a.t?h:0n);if(n<0n)throw Error("negative histogram");let z=pow(f(c),n,up);v=up?ceil(v*z,S):v*z/S;if(!v)break}return v}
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
    let joint=can?pow(f(a),h,inactive<=active):S;let conditioned=can?(joint*inactive+(S-joint)*active)/S:prod;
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
const fs=require('node:fs');
const docs=process.argv.slice(2).map(p=>fs.readFileSync(p,'utf8'));
const receipt=s=>JSON.parse(s.split('\x60\x60\x60json\n')[1].split('\n\x60\x60\x60')[0]);
const input=JSON.parse(docs[1].split('\n').find(x=>x.startsWith('const input=')).slice(12,-1));
const oldCode=docs[0].split('\x60\x60\x60js\n')[1].split('\n\x60\x60\x60')[0].split('\nconst fs=require')[0];
const old=eval('('+oldCode+')')(input,receipt(docs[2]),receipt(docs[3]));
if(JSON.stringify(old)!==JSON.stringify(receipt(docs[0])))throw Error('baseline mismatch');
const result=replay(input,receipt(docs[2]),receipt(docs[3]));
const comparisons=result.results.map((v,i)=>({r:v.r,q:v.q,previous:old.results[i].lower,new:v.lower,improvementNumerator:String(BigInt(old.results[i].upperNumerator)-BigInt(v.upperNumerator))}));
if(!comparisons.every(v=>v.new>v.previous&&BigInt(v.improvementNumerator)>0n))throw Error('not strict');
console.log(JSON.stringify({classChecks:classChecks(),result,comparisons},null,2));
```

Changes to the previous replay: [["if(can)eligible++;","if(can)eligible++; const h=can?BigInt(a.a.filter(v=>v===1).length):0n;"],["(F.get(a.t)||0n)+2n","(F.get(a.t)||0n)+1n+h"],["(remove&&t===a.t?1n:0n)","(remove&&t===a.t?h:0n)"],["let conditioned=can?(f(a)*inactive+(S-f(a))*active)/S:prod;","let joint=can?pow(f(a),h,inactive<=active):S;let conditioned=can?(joint*inactive+(S-joint)*active)/S:prod;"]]

## Executed receipt

```json
{
  "classChecks": {
    "central": 455,
    "classes": 8605,
    "children": 16040,
    "incidence": 301180,
    "distinctClassPairs": 89412,
    "singletonTransfers": 330
  },
  "result": {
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
        "conditioningSavingNumerator": "951804555006793247386039445197610684039614894080",
        "plainUpperNumerator": "27937657486694206579829741359853743850636734293613728",
        "eligibleTypes": 24,
        "strictTypes": 24,
        "strictEndpoints": 566,
        "previous": 918938867,
        "lower": 918941629,
        "upperNumerator": "27936705682139199786582355320408546239952694678719648",
        "upperDenominator": "344649238497994142121984000000000000000000000000000000",
        "improvementNumerator": "951804555006793247386039445197610684039614894080",
        "additionalSavingNumerator": "30710739766368563296399931258189948070988710743040",
        "testedTypes": 24,
        "improvedTypes": 24,
        "subgroups": 2280
      },
      {
        "r": 20,
        "g": 2,
        "q": 88,
        "conditioningSavingNumerator": "238676756260658923963721295504914628526029517579920985559040000",
        "plainUpperNumerator": "36384647908766691447995375263332235276123506577571571386255947698400",
        "eligibleTypes": 24,
        "strictTypes": 24,
        "strictEndpoints": 334,
        "previous": 953090075,
        "lower": 953090383,
        "upperNumerator": "36384409232010430789071411542036730361494980548053991465270388658400",
        "upperDenominator": "775627936381895764407110123826159026176000000000000000000000000000000",
        "improvementNumerator": "238676756260658923963721295504914628526029517579920985559040000",
        "additionalSavingNumerator": "29944999426263524603320066864796389657326990326965551017594880000",
        "testedTypes": 24,
        "improvedTypes": 24,
        "subgroups": 4200
      }
    ]
  },
  "comparisons": [
    {
      "r": 14,
      "q": 48,
      "previous": 918939036,
      "new": 918941629,
      "improvementNumerator": "893637481307892485198087005068818638301157112320"
    },
    {
      "r": 20,
      "q": 88,
      "previous": 953090088,
      "new": 953090383,
      "improvementNumerator": "228798308510951641943055452819201448616833790358702865776640000"
    }
  ]
}
```
