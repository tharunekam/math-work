# Exact gap-two selected-retention probability by multiplicity classes

Disjoint repeated-fibre lower strand. Root IN_PROGRESS. Dependencies: full-partition selection 303f1479b8ceecc65ff5c379c0625134c7621a64; selected-retention cda5d6e14313e24ea3e4cf535736da94131a20fb; exact excess class conditioning 919294aa467d69f4621fbfc123217a0873777171.

**All ranks and gaps.** Fix a labelled rank-r occupancy A, its selected status and priority y. Use the independent excess-class nonblocking variables from the preceding note, with probability F_u. Let g=k-r. Condition on every class with 1<=|u|<g. For each extension e of total g, the parent A+e can select A iff all its proper nonzero excess classes u<=e are nonblocking and its unique remaining maximal excess class e is nonblocking. The latter variables are independent across e and independent of the conditioned classes. Empty classes have F_u=1. Thus the exact conditional probability of never choosing A is
  E[ product over e with all proper nonzero u<=e nonblocking of (1-F_e) ].
This is an identity, not a Harris bound; it gives a finite all-rank formula. The probability is nondecreasing in y by coupling every competing child's initial selection and priority.

**Gap two.** Write F_i=F_{e_i}, F_{ii}=F_{2e_i}, F_{ij}=F_{e_i+e_j} (i!=j). Conditional on the set T of nonblocking singleton classes, the failure probability is exactly product_{i in T}(1-F_{ii}) product_{i<j in T}(1-F_{ij}). Average over independent membership with probabilities F_i. For multiplicity-partition selection probabilities and equal fibre masses, coordinate permutations fixing A imply F_i depends only on A_i, and F_{ii},F_{ij} depend only on the indicated coordinate multiplicities and whether the coordinates coincide. Group coordinates with the same A_i; let m_h be each group size, c_h its number of nonblocking singleton classes. The exact failure probability is the sum over 0<=c_h<=m_h of

  product_h binom(m_h,c_h) F_h^c_h (1-F_h)^(m_h-c_h)
    (1-F_{hh}^{loop})^c_h (1-F_{hh}^{pair})^binom(c_h,2)
  * product_{h<l} (1-F_{hl}^{pair})^(c_h c_l).

The class histograms can be obtained without enumerating labelled competitors: the singleton class at i is the rank-child histogram of A+e_i minus A. The loop class at i is the histogram of A+2e_i minus A and the singleton class i; the pair class at i,j is the histogram of A+e_i+e_j minus A and both singleton classes. The subtracted classes are disjoint by positive excess. This yields exact multiplicity counts and allows polynomially many count states for a fixed number of distinct coordinate multiplicities. For gap two it removes the correlation approximation completely, before numerical integration.

**Certificate.** Use the same q, p and 24 largest positive-selection mass types from the previous selected-retention refinement. Evaluate the exact formula with nonnegative directed fixed-point lower bounds (live probability rounded down; blocked probability one minus upward-rounded live probability; similarly maximal-class failure). A 32-bin left Riemann sum is rigorous by monotonicity of the exact probability. Subtract only the positive difference from an upward-rounded 16-bin independent-parent saving (the latter dominates the previously credited lower saving), using the original selected-retention numerator so no later refinement is double counted. The previous joint-transfer certificate is compared, not used as a numerical dependency of the new bound. Prior selected numerator and probability vectors are pinned dependencies, not independently recomputed. Regression directly enumerates labelled competitors and compares class histograms; also enumerates every Boolean configuration for q=2..4 at half probabilities. No Lean formalization, global optimum, explicit large cover or literature priority asserted.

## Literal replay (Node.js)

Run with full-partition, selected-retention, joint-conditioning Markdown notes as three arguments.

```js
function replay(input,selected,prior) {
 const S=10n**30n,P=10n**9n,D=32,ceil=(a,b)=>(a+b-1n)/b;
 const fac=[1n];for(let i=1;i<=100;i++)fac.push(fac[i-1]*BigInt(i));
 const bin=(n,k)=>fac[n]/fac[k]/fac[n-k];
 const key=a=>a.filter(x=>x>0).sort((a,b)=>b-a).join(",");
 const parse=t=>t?t.split(",").map(Number):[];
 const add=(m,k,n=1n)=>m.set(k,(m.get(k)||0n)+n);
 function* parts(n,max=n,a=[]){if(!n){yield a;return}for(let i=Math.min(n,max);i>=1;i--)yield*parts(n-i,i,[...a,i])}
 function* comps(n,q,a=[]){if(q===1){yield [...a,n];return}for(let i=0;i<=n;i++)yield*comps(n-i,q-1,[...a,i])}
 function hist(a){const m=new Map();for(let v of a)add(m,v);return [...m].map(([v,n])=>[v,Number(n)])}
 const w=(a,r)=>fac[r]/a.reduce((x,v)=>x*fac[v],1n);
 function labels(a,q){let v=fac[q]/fac[q-a.length];for(let [,m]of hist(a))v/=fac[m];return v}
 function children(t,g){const a=parse(t),m=new Map();for(let i=0;i<a.length;i++){if(g===1||a[i]>=2){const b=a.slice();b[i]-=g;add(m,key(b))}if(g===2)for(let j=i+1;j<a.length;j++){const b=a.slice();b[i]--;b[j]--;add(m,key(b))}}return m}
 function minus(h,...subs){let m=new Map(h);for(let sub of subs)for(let [t,n] of sub){const z=(m.get(t)||0n)-n;if(z<0n)throw Error("negative class");if(z)m.set(t,z);else m.delete(t)}return m}
 function pow(a,n,up=false){let v=S;const mul=(x,y)=>up?ceil(x*y,S):x*y/S;for(;n;n=Math.floor(n/2)){if(n%2)v=mul(v,a);if(n>=2)a=mul(a,a)}return v}
 function classes(A,get){let t=key(A),central=new Map([[t,1n]]),groups=hist(A).map(([v,m])=>({v,m,indices:A.map((x,i)=>x===v?i:-1).filter(i=>i>=0)}));
  const extend=(i,j)=>{const b=A.slice();b[i]++;if(j!==undefined)b[j]++;return key(b)};
  const singles=groups.map(g=>minus(get(extend(g.indices[0]),1),central));
  const loops=[],pairs=groups.map(()=>[]),all=new Map();
  for(let i=0;i<groups.length;i++){let g=groups[i],v=g.indices[0],t=extend(v,v);loops[i]=minus(get(t,2),central,singles[i]);add(all,t,BigInt(g.m));for(let j=0;j<=i;j++){let h=groups[j];if(i===j&&g.m<2){pairs[i][j]=new Map();continue}let u=i===j?g.indices[1]:h.indices[0],s=extend(v,u);pairs[i][j]=minus(get(s,2),central,singles[i],singles[j]);add(all,s,i===j?bin(g.m,2):BigInt(g.m*h.m))}}
  return {groups,singles,loops,pairs,all};
 }
 let centralChecks=0,classChecks=0,childChecks=0;
 const same=(x,y)=>x.size===y.size&&[...x].every(([t,n])=>y.get(t)===n);
 for(let r=3;r<=7;r++)for(let q=2;q<=4;q++)for(let A of comps(r,q)){
  centralChecks++;const z=classes(A,children),C=[...comps(r,q)];
  function direct(i,j){let U=A.map(()=>0);U[i]++;if(j!==undefined)U[j]++;const m=new Map();for(let c of C)if(c.every((v,l)=>Math.max(0,v-A[l])===U[l])){add(m,key(c));childChecks++}return m}
  for(let i=0;i<z.groups.length;i++){const g=z.groups[i],v=g.indices[0];if(!same(z.singles[i],direct(v))||!same(z.loops[i],direct(v,v)))throw Error("singleton or loop class");classChecks+=2;
   for(let j=0;j<=i;j++){if(i===j&&g.m<2)continue;const u=i===j?g.indices[1]:z.groups[j].indices[0];if(!same(z.pairs[i][j],direct(v,u)))throw Error("pair class");classChecks++}}
 }
 let probabilityChecks=0;
 for(let q=2;q<=4;q++){
  const E=[];for(let i=0;i<q;i++)for(let j=0;j<=i;j++)E.push([i,j]);let brute=0n;
  for(let mask=0;mask<2**(q+E.length);mask++){let fail=true;for(let h=0;h<E.length;h++){const [i,j]=E[h];if((mask>>i&1)&&(mask>>j&1)&&(mask>>(q+h)&1)){fail=false;break}}if(fail)brute++;probabilityChecks++}
  let formula=0n;for(let c=0;c<=q;c++)formula+=bin(q,c)*2n**BigInt(E.length-c*(c+1)/2);if(formula!==brute)throw Error("probability formula");
 }
 const results=[];
 for(let row of input.filter(x=>x[1]===2)){
  const [r,g,q]=row,lit=row[7],base=selected.results.find(x=>x.r===r&&x.g===g),old=prior.result.results.find(x=>x.r===r&&x.g===g),den=BigInt(q)**BigInt(r),rank=new Map(),cache=new Map();
  for(let a of parts(r)){if(a.length>q)continue;let t=key(a),W=w(a,r);rank.set(t,{a,t,w:W,W:W*labels(a,q),p:BigInt(lit[t])*S/P})}
  if([...rank.values()].reduce((v,a)=>v+a.W,0n)!==den)throw Error("mass");
  const get=(t,g)=>{let k=g+":"+t;if(!cache.has(k))cache.set(k,children(t,g));return cache.get(k)};
  const tested=[...rank.values()].filter(a=>a.p>0n).sort((a,b)=>a.W>b.W?-1:a.W<b.W?1:a.t<b.t?-1:1).slice(0,24);
  let delta=0n,states=0,improvedTypes=0;
  for(let a of tested){
   const A=[...a.a,...Array(q-a.a.length).fill(0)],{groups,singles,loops,pairs,all}=classes(A,get);
   if([...all.values()].reduce((x,y)=>x+y,0n)!==bin(q+1,2))throw Error("extension count");
   let oldSum=0n,newSum=0n;
   for(let j=0;j<D;j++){
    const f=c=>c.w<a.w?S-c.p:c.w===a.w?S-c.p*BigInt(j)/BigInt(D):S;
    function prob(H,up,central=false){let v=S;for(let [t,n0]of H){const c=rank.get(t),n=Number(n0-(central&&t===a.t?1n:0n));let z=pow(f(c),n,up);v=up?ceil(v*z,S):v*z/S;if(!v)break}return v}
    if(j%2===0){let z=S;for(let [t,n]of all)z=ceil(z*pow(S-prob(get(t,2),false,true),Number(n),true),S);oldSum+=z}
    const order=groups.map((_,i)=>i).sort((i,j)=>groups[i].m-groups[j].m),local=[],cross=[];
    for(let i=0;i<groups.length;i++){let m=groups[i].m,live=prob(singles[i],false),dead=S-prob(singles[i],true),loop=S-prob(loops[i],true),pair=S-prob(pairs[i][i],true);local[i]=[];
     for(let c=0;c<=m;c++){let z=bin(m,c)*(pow(live,c)*pow(dead,m-c)/S);z=z*pow(loop,c)/S;z=z*pow(pair,c*(c-1)/2)/S;local[i][c]=z}
     cross[i]=[];for(let h=0;h<i;h++){let v=S-prob(pairs[i][h],true),n=m*groups[h].m,arr=[S];for(let c=1;c<=n;c++)arr.push(arr[c-1]*v/S);cross[i][h]=arr}
    }
    const counts=Array(groups.length).fill(0);
    function sum(pos,weight){if(!weight)return 0n;if(pos===order.length){states++;return weight}let i=order[pos],out=0n;for(let c=0;c<local[i].length;c++){let z=weight*local[i][c]/S;if(!z)continue;for(let h=0;h<pos&&z;h++){let l=order[h];z=z*cross[Math.max(i,l)][Math.min(i,l)][c*counts[l]]/S}counts[i]=c;out+=sum(pos+1,z)}return out}
    const value=sum(0,S);if(value>S)throw Error("probability >1");newSum+=value;
   }
   const U=ceil(a.p*ceil(oldSum,16n),S),L=a.p*(newSum/32n)/S;
   if(L>U){delta+=a.W*(L-U);improvedTypes++}
  }
  const upper=BigInt(base.upperNumerator)-delta,oldUpper=BigInt(old.upperNumerator);
  if(BigInt(base.upperDenominator)!==den*S||BigInt(old.upperDenominator)!==den*S||upper<0n)throw Error("denominator");
  results.push({r,g,q,previous:old.lower,lower:Number((den*S-upper)*P/(den*S)),upperNumerator:String(upper),upperDenominator:String(den*S),additionalSavingNumerator:String(delta),improvementNumerator:String(oldUpper-upper),testedTypes:tested.length,improvedTypes,nonzeroCountStates:states});
 }
 return {scale:String(S),priorityBins:D,centralChecks,classChecks,childChecks,probabilityChecks,results};
}
const fs=require("node:fs");
const docs=process.argv.slice(2).map(p=>fs.readFileSync(p,"utf8"));
const receipt=s=>JSON.parse(s.split("\x60\x60\x60json\n")[1].split("\n\x60\x60\x60")[0]);
const input=JSON.parse(docs[0].split("\n").find(x=>x.startsWith("const input=")).slice(12,-1));
console.log(JSON.stringify(replay(input,receipt(docs[1]),receipt(docs[2])),null,2));
```

## Executed receipt

```json
{
  "scale": "1000000000000000000000000000000",
  "priorityBins": 32,
  "centralChecks": 455,
  "classChecks": 4103,
  "childChecks": 6593,
  "probabilityChecks": 16928,
  "results": [
    {
      "r": 14,
      "g": 2,
      "q": 48,
      "previous": 918941629,
      "lower": 919023863,
      "upperNumerator": "27908363758525744769762404990864134405606128240073888",
      "upperDenominator": "344649238497994142121984000000000000000000000000000000",
      "additionalSavingNumerator": "59052663379823580116350260802601782417555149388800",
      "improvementNumerator": "28341923613455016819950329544411834346566438645760",
      "testedTypes": 24,
      "improvedTypes": 24,
      "nonzeroCountStates": 380606
    },
    {
      "r": 20,
      "g": 2,
      "q": 88,
      "previous": 953090383,
      "lower": 953106837,
      "upperNumerator": "36371646936523993102031379620054329660219951129358335692504754098400",
      "upperDenominator": "775627936381895764407110123826159026176000000000000000000000000000000",
      "additionalSavingNumerator": "42707294912701211643351988847197090932356409022621323783229440000",
      "improvementNumerator": "12762295486437687040031921982400701275029418695655772765634560000",
      "testedTypes": 24,
      "improvedTypes": 24,
      "nonzeroCountStates": 904478
    }
  ]
}
```
