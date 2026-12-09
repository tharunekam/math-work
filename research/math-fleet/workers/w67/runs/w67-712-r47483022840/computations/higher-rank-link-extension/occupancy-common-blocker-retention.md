# All-rank common-blocker conditioned retention

Disjoint repeated-fibre lower strand. Prior selected-child retention certificate: cda5d6e14313e24ea3e4cf535736da94131a20fb (occupancy-selected-retention-harris.md); full partition probability vectors: 303f1479b8ceecc65ff5c379c0625134c7621a64. Root IN_PROGRESS.

For a fixed selected child a and fixed priority y, a competitor c blocks a if c is cheaper and selected, or if c has equal weight, is selected and has earlier priority. These are independent Bernoulli blockers conditional on a,y. Write f_c for its nonblocking probability. In each parent b containing a, H_b = product of f_c over its competitors is the probability b chooses a.

Partition the parents containing a into arbitrary groups G. For each group choose any common subset B of competitors contained in every parent of G. Write F = product of f_c over B, and K_b = product of f_c over competitors outside B, so H_b=F K_b (even when F=0). The event that no parent of G chooses a occurs automatically when any common blocker fires; conditional on no common blocker firing, Harris on the remaining independent blockers gives a probability at least product_{b in G}(1-K_b). Thus the group failure probability is at least 1-F+F product_{b in G}(1-K_b). Group failure events are increasing in the independent blocker indicators, so another application of Harris gives the lower bound on global failure
  product_G [1-F_G+F_G product_{b in G}(1-K_b)].
For each group this is at least product_{b in G}(1-F K_b): apply Harris to a single common Bernoulli variable with nonblocking probability F, together with independent auxiliary Bernoulli variables with probabilities K_b. Equivalently the functions 1-Z K_b are comonotone in Z in {0,1}, and their product expectation dominates the product of their expectations. Strict if 0<F<1 and at least two K_b positive. This works for arbitrary finite weighted child-parent systems. Multiplying by w_a p_a and integrating over y supplies a stronger certified saving from selected-child retention. Since the actual failure probability increases in y, any lower bound at the left endpoint is valid throughout the interval, irrespective of estimator monotonicity.

For occupancy a sorted and zero padded, partition its parents b by the first occupied coordinate i with b_i>a_i, with a final group if every occupied coordinate is unchanged. For each occupied-coordinate group use common competitors c=a+e_i-e_j for all other occupied j for which w_c<=w_a. They are distinct labelled children of every parent in that group; the final group uses empty B. The group parent histogram is obtained by assigning a positive increment to i and distributing the remaining g deletions/increments among later coordinate classes, with binomial choices for equal starting multiplicities. The executable replay exhaustively checks these histograms against direct labelled extensions and checks common-child containment. For each of the six preceding parameter pairs it uses the 24 largest mass types with positive selection probability, the same q, p, and sixteen priority bins. It subtracts only an additional certified saving from the old upper numerator: an upward rounded bound on the exact old Riemann saving for each tested class is subtracted from a downward rounded bound on the refined saving, taking max(0,difference). Therefore even if the old receipt used downward rounding or a different multiplication order, the additional saving is valid. Untested classes retain the previous certified savings. H/F is bounded above by upward H divided by downward F (clamped at 1); if F lower is zero use K_b<=1, and if F upper is zero the group failure is certain. All BigInt arithmetic at scale 10^30. Exact old upper numerator is reused from the preceding certificate dependency, not independently replayed. No global optimum, explicit large cover, literature priority, exact closed case or Lean verdict claimed.

## Literal replay (Node.js)

Extract the following code to a JS file; pass the pinned full-partition markdown and selected-retention markdown in that order. Both inputs are parsed as JSON, not executed.

```js
function replay(input,old){
const S=10n**30n,P=1000000000n,D=16n,ceil=(a,b)=>(a+b-1n)/b;
const fac=[1n];for(let i=1;i<=50;i++)fac.push(fac[i-1]*BigInt(i));
const bin=(n,k)=>{if(k<0||k>n)return 0n;let v=1n;for(let i=1;i<=k;i++)v=v*BigInt(n-i+1)/BigInt(i);return v};
function* parts(n,max=n,a=[]){if(!n){yield a;return}for(let i=Math.min(n,max);i>=1;i--)yield*parts(n-i,i,[...a,i])}
function* comps(n,q,a=[]){if(q===1){yield [...a,n];return}for(let i=0;i<=n;i++)yield*comps(n-i,q-1,[...a,i])}
function hist(a){let h=[];for(let x of a){if(h.length&&h[h.length-1][0]===x)h[h.length-1][1]++;else h.push([x,1])}return h}
const key=a=>a.filter(x=>x>0).sort((a,b)=>b-a).join(",");
const weight=(a,n)=>fac[n]/a.reduce((x,v)=>x*fac[v],1n);
function labels(a,q){let x=1n;for(let i=0;i<a.length;i++)x*=BigInt(q-i);for(let [,m] of hist(a))x/=fac[m];return x}
function add(M,k,n){M.set(k,(M.get(k)||0n)+n)}
function children(b,g){
  let H=hist(b),C=new Map();
  function walk(i,rem,ways,a){if(i===H.length){if(!rem)add(C,key(a),ways);return}
    let [v,m]=H[i];
    function group(d,left,rr,w,tail){
      if(d>Math.min(v,rem)||!rr||!left){walk(i+1,rr,w,[...a,...tail,...Array(left).fill(v)]);return}
      for(let j=0;j<=Math.min(left,Math.floor(rr/d));j++)group(d+1,left-j,rr-j*d,w*bin(left,j),[...tail,...Array(j).fill(v-d)])
    }group(1,m,rem,ways,[])
  }walk(0,g,1n,[]);return C
}
// Suffix additions, with a positive first increment at an occupied coordinate,
// or final group in which all occupied coordinates are unchanged.
function extensions(a,q,g,i){
 let s=a.length,C=new Map(),tail=[...a.slice(i+(i<s?1:0)),...Array(q-s).fill(0)],H=hist(tail);
 function walk(z,rem,ways,b){
  if(z===H.length){if(!rem)add(C,key(b),ways);return}
  let [v,m]=H[z];
  function group(d,left,rr,w,t){
    if(d>rem||!rr||!left){walk(z+1,rr,w,[...b,...t,...(v?Array(left).fill(v):[])]);return}
    for(let j=0;j<=Math.min(left,Math.floor(rr/d));j++)group(d+1,left-j,rr-j*d,w*bin(left,j),[...t,...Array(j).fill(v+d)])
  }group(1,m,rem,ways,[])
 }
 if(i===s)walk(0,g,1n,a);
 else for(let d=1;d<=g;d++)walk(0,g-d,1n,[...a.slice(0,i),a[i]+d]);
 return C
}
function common(a,i){
 let m=new Map(),w=weight(a,a.reduce((x,y)=>x+y,0));if(i===a.length)return m;
 for(let j=0;j<a.length;j++)if(j!==i){
   let c=[...a];c[i]++;c[j]--;if(weight(c,a.reduce((x,y)=>x+y,0))<=w)add(m,key(c),1n)
 }return m
}
let extensionChecks=0,explicitParents=0,commonChecks=0;
for(let r=3;r<=7;r++)for(let g=1;g<=3;g++)for(let q=1;q<=4;q++)for(let a of parts(r)){
 if(a.length>q)continue;
 const s=a.length,A=[...a,...Array(q-s).fill(0)],by=Array.from({length:s+1},()=>new Map());
 for(let d of comps(g,q)){
  let i=d.findIndex(x=>x>0);i=Math.min(i,s);let b=A.map((v,j)=>v+d[j]);add(by[i],key(b),1n);explicitParents++;
  if(i<s)for(let j=0;j<s;j++)if(j!==i){let c=[...A];c[i]++;c[j]--;if(c.some((v,z)=>v>b[z]))throw Error("common blocker not contained");commonChecks++}
 }
 for(let i=0;i<=s;i++){let z=extensions(a,q,g,i);if(z.size!==by[i].size||[...z].some(([k,n])=>by[i].get(k)!==n))throw Error("extension mismatch");extensionChecks++}
}
function pow(a,n,up){if(n<0n)throw Error("negative exponent");let v=S;const mul=(x,y)=>up?ceil(x*y,S):x*y/S;while(n){if(n&1n)v=mul(v,a);n>>=1n;if(n)a=mul(a,a)}return v}
const results=[];
for(let row of input){
 let [r,g,q]=row,k=r+g,lit=row[7],prev=old.results.find(x=>x.r===r&&x.g===g),den=BigInt(q)**BigInt(r);
 let rank=new Map(),parents=new Map();
 for(let a of parts(r)){if(a.length>q)continue;let t=key(a),w=weight(a,r),L=labels(a,q);rank.set(t,{a,t,w,W:w*L,p:BigInt(lit[t])*S/P})}
 if([...rank.values()].reduce((v,a)=>v+a.W,0n)!==den)throw Error("rank mass");
 function getParent(t){if(!parents.has(t))parents.set(t,[...children(t.split(",").map(Number),g)].map(([u,n])=>({a:rank.get(u),n})));return parents.get(t)}
 // Choose the 24 largest positive-selection mass classes. Fixed deterministic tie-break.
 let tested=[...rank.values()].filter(a=>a.p>0n).sort((a,b)=>a.W>b.W?-1:a.W<b.W?1:a.t<b.t?-1:1).slice(0,24);
 let delta=0n,improvedTypes=0,groupCount=0,groupIncidences=0,details=[];
 for(let a of tested){
  let groups=[],all=new Map();
  for(let i=0;i<=a.a.length;i++){
   let C=extensions(a.a,q,g,i);if(!C.size)continue;
   let B=common(a.a,i);
   for(let [t,m] of C){add(all,t,m);let hist=getParent(t);if(!hist.some(x=>x.a.t===a.t))throw Error("missing central");for(let [c,n] of B)if((hist.find(x=>x.a.t===c)?.n||0n)<n+(c===a.t?1n:0n))throw Error("missing common");groupIncidences++}
   groups.push({C,B});groupCount++;
  }
  if([...all.values()].reduce((x,y)=>x+y,0n)!==bin(q+g-1,g))throw Error("parent incidence total");
  let oldSum=0n,newSum=0n;
  for(let j=0n;j<D;j++){
   function f(c){return c.w<a.w?S-c.p:c.w===a.w?S-c.p*j/D:S}
   let H=new Map(),oldProd=S,oldLow=S;
   for(let [t,m] of all){
     let lo=S,hi=S;
     for(let x of getParent(t)){if(x.a.w>a.w)continue;let n=x.n-(x.a.t===a.t?1n:0n);if(n===0n)continue;let z=f(x.a);lo=lo*pow(z,n,false)/S;hi=ceil(hi*pow(z,n,true),S)}
     H.set(t,{lo,hi});oldProd=ceil(oldProd*pow(S-lo,m,true),S);oldLow=oldLow*pow(S-hi,m,false)/S;
   }
   let grouped=S;
   for(let {C,B} of groups){
     let Flo=S,Fhi=S;
     for(let [t,n] of B){let z=f(rank.get(t));Flo=Flo*pow(z,n,false)/S;Fhi=ceil(Fhi*pow(z,n,true),S)}
     let prod=S;
     if(Fhi!==0n){
       for(let [t,m] of C){
         let ch=Flo===0n?S:ceil(H.get(t).hi*S,Flo);if(ch>S)ch=S;
         prod=prod*pow(S-ch,m,false)/S;if(!prod)break;
       }
     }
     let fac=S-ceil(Fhi*(S-prod),S);
     grouped=grouped*fac/S;if(!grouped)break;
   }
   oldSum+=oldProd;newSum+=grouped>oldLow?grouped:oldLow;
  }
  let oldU=ceil(a.p*ceil(oldSum,D),S),newL=a.p*(newSum/D)/S;
  let gain=newL>oldU?a.W*(newL-oldU):0n;
  if(gain){improvedTypes++;delta+=gain;details.push({type:a.t,gainNumerator:String(gain)})}
 }
 let upper=BigInt(prev.upperNumerator)-delta;
 if(upper<0n||BigInt(prev.upperDenominator)!==den*S)throw Error("prior receipt mismatch");
 let lower=Number((den*S-upper)*P/(den*S));
 results.push({r,g,q,previous:prev.lower,lower,upperNumerator:String(upper),upperDenominator:String(den*S),additionalSavingNumerator:String(delta),testedTypes:tested.length,improvedTypes,groupCount,groupIncidences,details});
}
return {scale:String(S),priorityBins:Number(D),extensionChecks,explicitParents,commonChecks,results};
}
const fs=require("node:fs");
const full=fs.readFileSync(process.argv[2],"utf8"),prev=fs.readFileSync(process.argv[3],"utf8");
const input=JSON.parse(full.split("\n").find(x=>x.startsWith("const input=")).slice(12,-1));
const old=JSON.parse(prev.split("\x60\x60\x60json\n")[1].split("\n\x60\x60\x60")[0]);
console.log(JSON.stringify(replay(input,old),null,2));
```

## Executed receipt

```json
{
  "scale": "1000000000000000000000000000000",
  "priorityBins": 16,
  "extensionChecks": 786,
  "explicitParents": 1828,
  "commonChecks": 2364,
  "results": [
    {
      "r": 14,
      "g": 2,
      "q": 48,
      "previous": 918852522,
      "lower": 918858540,
      "upperNumerator": "27965342156160887774640637037589883221196727193218208",
      "upperDenominator": "344649238497994142121984000000000000000000000000000000",
      "additionalSavingNumerator": "2074265744680575238118214076852966826956196244480",
      "testedTypes": 24,
      "improvedTypes": 19,
      "groupCount": 260,
      "groupIncidences": 778,
      "details": [
        {
          "type": "2,1,1,1,1,1,1,1,1,1,1,1,1",
          "gainNumerator": "762279413486861464839288540286679806176986726400"
        },
        {
          "type": "2,2,1,1,1,1,1,1,1,1,1,1",
          "gainNumerator": "24559850604535015928006723863808044387504742400"
        },
        {
          "type": "1,1,1,1,1,1,1,1,1,1,1,1,1,1",
          "gainNumerator": "1124123648717429193005777684925413033214228480000"
        },
        {
          "type": "2,2,2,1,1,1,1,1,1,1,1",
          "gainNumerator": "1102509816576338855041933380745043271168000"
        },
        {
          "type": "3,2,1,1,1,1,1,1,1,1,1",
          "gainNumerator": "3556540055767601261649651081159928640126976000"
        },
        {
          "type": "3,1,1,1,1,1,1,1,1,1,1,1",
          "gainNumerator": "147869310062645065446282162434194134823751270400"
        },
        {
          "type": "3,2,2,1,1,1,1,1,1,1",
          "gainNumerator": "8453639706500575867220133180539295744000"
        },
        {
          "type": "2,2,2,2,1,1,1,1,1,1",
          "gainNumerator": "385033978833599702662159104000"
        },
        {
          "type": "3,2,2,2,1,1,1,1,1",
          "gainNumerator": "6140706223485689856000"
        },
        {
          "type": "4,2,1,1,1,1,1,1,1,1",
          "gainNumerator": "77434265302280477165992567850067612980736000"
        },
        {
          "type": "4,1,1,1,1,1,1,1,1,1,1",
          "gainNumerator": "11153313736392766300007203965901796699017420800"
        },
        {
          "type": "3,3,1,1,1,1,1,1,1,1",
          "gainNumerator": "40441065674073311360242070021846304354816000"
        },
        {
          "type": "3,3,2,1,1,1,1,1,1",
          "gainNumerator": "1238307257774121023237717154041856000"
        },
        {
          "type": "4,2,2,1,1,1,1,1,1",
          "gainNumerator": "1298045074735316024770419777314304000"
        },
        {
          "type": "4,3,1,1,1,1,1,1,1",
          "gainNumerator": "899722736445766942903353022010167308288000"
        },
        {
          "type": "5,1,1,1,1,1,1,1,1,1",
          "gainNumerator": "603028042391254129910004204490568582357913600"
        },
        {
          "type": "5,2,1,1,1,1,1,1,1",
          "gainNumerator": "753954847425077231242103823351972775526400"
        },
        {
          "type": "4,3,2,1,1,1,1,1",
          "gainNumerator": "11293709577660360840022351718400"
        },
        {
          "type": "5,2,2,1,1,1,1,1",
          "gainNumerator": "5723907817160413409690679598080"
        }
      ]
    },
    {
      "r": 14,
      "g": 3,
      "q": 136,
      "previous": 976987458,
      "lower": 976987576,
      "upperNumerator": "17041470592150980570864537462647033580143807597785823367040",
      "upperDenominator": "740533512646847684000786415616000000000000000000000000000000",
      "additionalSavingNumerator": "87710394315986420348804102897504523980108905834905600",
      "testedTypes": 24,
      "improvedTypes": 5,
      "groupCount": 260,
      "groupIncidences": 1618,
      "details": [
        {
          "type": "1,1,1,1,1,1,1,1,1,1,1,1,1,1",
          "gainNumerator": "87710257934526042628690988523930809722640463052800000"
        },
        {
          "type": "2,1,1,1,1,1,1,1,1,1,1,1,1",
          "gainNumerator": "135315962866195689650097155133438536900198400000"
        },
        {
          "type": "3,1,1,1,1,1,1,1,1,1,1,1",
          "gainNumerator": "1064416842965783111321317990308634548633600000"
        },
        {
          "type": "4,1,1,1,1,1,1,1,1,1,1",
          "gainNumerator": "1080447746294849733918729858436338961612800"
        },
        {
          "type": "5,1,1,1,1,1,1,1,1,1",
          "gainNumerator": "220812345503221181860651860654988492800"
        }
      ]
    },
    {
      "r": 14,
      "g": 4,
      "q": 144,
      "previous": 993171076,
      "lower": 993171086,
      "upperNumerator": "11257098801771748298436037149496052528701870481411019497088",
      "upperDenominator": "1648446623609512543951043690496000000000000000000000000000000",
      "additionalSavingNumerator": "16538432269656688907814742837257320524464161525760000",
      "testedTypes": 24,
      "improvedTypes": 1,
      "groupCount": 260,
      "groupIncidences": 3003,
      "details": [
        {
          "type": "1,1,1,1,1,1,1,1,1,1,1,1,1,1",
          "gainNumerator": "16538432269656688907814742837257320524464161525760000"
        }
      ]
    },
    {
      "r": 20,
      "g": 2,
      "q": 88,
      "previous": 953051775,
      "lower": 953052592,
      "upperNumerator": "36413720936797199630402138606491837100976588130773110754245154738400",
      "upperDenominator": "775627936381895764407110123826159026176000000000000000000000000000000",
      "additionalSavingNumerator": "633294639494683272593002409689650175719407607846262042828800000",
      "testedTypes": 24,
      "improvedTypes": 19,
      "groupCount": 400,
      "groupIncidences": 1206,
      "details": [
        {
          "type": "2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1",
          "gainNumerator": "18467432114434843645210401700562850021263506627455322521600000"
        },
        {
          "type": "2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1",
          "gainNumerator": "245119009737352351450898134594425851181082924262620102656000000"
        },
        {
          "type": "2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1",
          "gainNumerator": "26426431504684182263077968820906773474734875263369216000000"
        },
        {
          "type": "1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1",
          "gainNumerator": "319384098097358421445256936399130625563661297483565870284800000"
        },
        {
          "type": "2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1",
          "gainNumerator": "6353767215740095797328865516061906363695397888000000"
        },
        {
          "type": "3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1",
          "gainNumerator": "3978469844757101564332657909817284877567515346071034265600000"
        },
        {
          "type": "3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1",
          "gainNumerator": "2366321049821909646756369791126651760446321524629504000000"
        },
        {
          "type": "3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1",
          "gainNumerator": "43313878634238486669478890914927074140411720188121897369600000"
        },
        {
          "type": "3,2,2,2,1,1,1,1,1,1,1,1,1,1,1",
          "gainNumerator": "20391452797573018136825555237671990069739520000000"
        },
        {
          "type": "4,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1",
          "gainNumerator": "145020835233809219299940242784457896979837849266380800000000"
        },
        {
          "type": "3,3,2,1,1,1,1,1,1,1,1,1,1,1,1",
          "gainNumerator": "29990107323722562672813821721237730110731385126912000000"
        },
        {
          "type": "3,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1",
          "gainNumerator": "129844144935200541016463388544376628365600807202570240000000"
        },
        {
          "type": "4,2,2,1,1,1,1,1,1,1,1,1,1,1,1",
          "gainNumerator": "18143534026784626632611388631174374905369114216448000000"
        },
        {
          "type": "4,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1",
          "gainNumerator": "2716715408076287111575767516064588252346075281639880294400000"
        },
        {
          "type": "3,3,2,2,1,1,1,1,1,1,1,1,1,1",
          "gainNumerator": "2902624024069389156946203412495410204672000000"
        },
        {
          "type": "4,2,2,2,1,1,1,1,1,1,1,1,1,1",
          "gainNumerator": "1330240576651637574440466100009897758720000000"
        },
        {
          "type": "4,3,2,1,1,1,1,1,1,1,1,1,1,1",
          "gainNumerator": "228610023798133399410749917649501904693471657984000000"
        },
        {
          "type": "4,3,1,1,1,1,1,1,1,1,1,1,1,1,1",
          "gainNumerator": "7747847826446095010779530310919034341703403318493184000000"
        },
        {
          "type": "5,2,1,1,1,1,1,1,1,1,1,1,1,1,1",
          "gainNumerator": "3581709290281552287628782017422178576233747168390348800000"
        }
      ]
    },
    {
      "r": 20,
      "g": 3,
      "q": 184,
      "previous": 990430069,
      "lower": 990430080,
      "upperNumerator": "18934974543356390174230493599253961601666057987794675912498632490002345440",
      "upperDenominator": "1978592963202085590291836779089567104867762176000000000000000000000000000000",
      "additionalSavingNumerator": "22956978959165016846338474344241790131947130970990918242366423040000",
      "testedTypes": 24,
      "improvedTypes": 5,
      "groupCount": 403,
      "groupIncidences": 2488,
      "details": [
        {
          "type": "2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1",
          "gainNumerator": "8377778315956630351828492535268805555963761462295980638208000000"
        },
        {
          "type": "1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1",
          "gainNumerator": "22948046994396023749808078477792134035443135250110996637632102400000"
        },
        {
          "type": "3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1",
          "gainNumerator": "548205416945397469029180060994361990051357196409110292070400000"
        },
        {
          "type": "4,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1",
          "gainNumerator": "5942897012450824175591202448458433005000169399825099161600000"
        },
        {
          "type": "5,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1",
          "gainNumerator": "38139078617885362602650944470524975602051816688704880640000"
        }
      ]
    },
    {
      "r": 20,
      "g": 4,
      "q": 192,
      "previous": 997868847,
      "lower": 997868847,
      "upperNumerator": "9877319218469439330904217246240857732011265590409108273049787125369479680",
      "upperDenominator": "4634731441075338416738293031299172154501758976000000000000000000000000000000",
      "additionalSavingNumerator": "2560636620542596213809939760029876984338239071814909046056550400000",
      "testedTypes": 24,
      "improvedTypes": 3,
      "groupCount": 403,
      "groupIncidences": 4610,
      "details": [
        {
          "type": "2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1",
          "gainNumerator": "4918306661114391618752634330677621464892178432000000"
        },
        {
          "type": "1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1",
          "gainNumerator": "2560636620542591295488540486720619519150672892591220607968870400000"
        },
        {
          "type": "3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1",
          "gainNumerator": "14738158917638712553235501602223545909248000000"
        }
      ]
    }
  ]
}
```
