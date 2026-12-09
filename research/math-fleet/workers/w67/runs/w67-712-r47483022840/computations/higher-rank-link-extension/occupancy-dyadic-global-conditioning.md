# Dyadic integration and arbitrary global blocker conditioning

Disjoint repeated-fibre lower strand; root IN_PROGRESS. Pinned dependencies: full partition probability vectors 303f1479b8ceecc65ff5c379c0625134c7621a64; selected-retention certificate cda5d6e14313e24ea3e4cf535736da94131a20fb; nested common-blocker certificate 86cb72092cd132a733260765c61103def1329be3.

For fixed central child selected at priority y, every equal-weight competitor has nonblocking probability 1-y p_c; lighter competitors have nonblocking probability 1-p_c. The leaf failure bound and all internal failure bounds in the previous tree are nondecreasing functions of y: products of nonnegative nondecreasing bounds are nondecreasing, and 1-F+F L=1-F(1-L) is nondecreasing when F is nonincreasing and L nondecreasing in [0,1]. Therefore splitting every left-Riemann interval into halves never worsens the exact tree integral lower bound. The gain is exactly (1/(2D)) times the sum of the midpoint-minus-left values. This is valid for all ranks and arbitrary finite weighted child-parent systems. The independent-parent savings already subtracted in the selected-retention certificate used 16 bins; keep its upward correction on those SAME 16 endpoints (even indices of the new 32-bin loop). Subtract only the positive difference against this correction; using a new baseline would not justify the asserted comparison. Directed BigInt arithmetic at 10^30, same q,p, 24 types at each rank, and prior certificate dependencies unchanged. This is an actual numerical refinement, not a new closed case.

## Further all-rank refinement theorem (not yet evaluated in the large occupancy instances)

Fix y. Let X be any single independent blocker, and let T be a valid common-blocker partition tree. Write L(T) for its unconditioned recursive lower bound, and L(T|X=x) for the SAME tree evaluated with X fixed, substituting nonblocking probability 0 or 1 and leaving all other blocker probabilities unchanged. Then

E_X L(T|X) >= L(T).

Proof by structural induction, with the invariant that all bounds are monotone increasing in each blocker activation probability. At a leaf the probability of failure is affine in X's activation probability, so averaging is exact. At an internal node, if X belongs to the common core, conditioning and averaging is exact because the descendant bounds no longer contain X. Otherwise the common nonblocking probability F is constant with respect to X. Each child bound L_i(X) is monotone increasing in the binary activation X. Positive association of these nonnegative monotone functions of one Bernoulli variable gives E product_i L_i(X) >= product_i E L_i(X) >= product_i L_i, using induction. Multiplication by F and addition of 1-F completes the argument. Thus conditioning on any set of blockers successively, even when their incidence spans unrelated subtrees, improves or preserves the recursive bound; conditioning on all gives the exact failure probability. Strict gain is possible even if no blocker is common to every parent: with three parents requiring nonblocking sets {X,A}, {X,B}, {C}, all five variables independent except the deliberately shared X (four distinct variables), a flat tree has failure product; conditioning on X strictly improves it for nondegenerate probabilities. This theorem avoids the restriction that each shared core fit the original partition hierarchy. No new numerical credit is claimed for this further theorem; it remains unformalized.

## Literal executable replay (Node.js)

Use the three pinned files in the order full-partition, selected-retention, nested-blocker. Only the third receipt is used as the comparison target. The original selected-retention upper numerator is the subtraction base. The 32-bin loop still uses the even-indexed 16-bin upward correction.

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
    newSum+=prod;
   }
   let U=ceil(a.p*ceil(oldSum,D/2n),S),L=a.p*(newSum/D)/S,gain=L>U?a.W*(L-U):0n;if(gain){delta+=gain;types++}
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
  "priorityBins": 32,
  "checks": 1524,
  "parentsChecked": 1828,
  "containment": 2415,
  "results": [
    {
      "r": 14,
      "g": 2,
      "q": 48,
      "previous": 918882099,
      "lower": 918938867,
      "upperNumerator": "27937657486694206579829741359853743850636734293613728",
      "upperDenominator": "344649238497994142121984000000000000000000000000000000",
      "improvementNumerator": "19565158717062296492138655386474910285119836730880",
      "additionalSavingNumerator": "29758935211361770049013891812992337386949095848960",
      "testedTypes": 24,
      "improvedTypes": 24,
      "subgroups": 2280
    },
    {
      "r": 20,
      "g": 2,
      "q": 88,
      "previous": 953057671,
      "lower": 953090075,
      "upperNumerator": "36384647908766691447995375263332235276123506577571571386255947698400",
      "upperDenominator": "775627936381895764407110123826159026176000000000000000000000000000000",
      "improvementNumerator": "25133678960062773024480931641153056449714345645185699471544320000",
      "additionalSavingNumerator": "29706322670002865679356345569291475028800960809385630032035840000",
      "testedTypes": 24,
      "improvedTypes": 24,
      "subgroups": 4200
    }
  ]
}
```

Limitations: original full probability and selected-retention numerator dependencies were not independently recomputed. The global conditioning extension is a mathematical proof, not a checked Lean bridge or a numerical claim. No explicit large cover, global optimum, literature priority, or exact density asserted.
