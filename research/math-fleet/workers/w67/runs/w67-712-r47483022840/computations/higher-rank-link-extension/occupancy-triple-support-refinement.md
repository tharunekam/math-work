# Triple-presence refinement of support-stratified Harris alteration

W67 lower strand, arbitrary rank and gap. Refine the previous class t=min(3,r-support(c)) by the bit h indicating whether some retained multiplicity is >=3. For each parent b, multiply factors sum_{d=0}^{b_i} x^d y^{[d=b_i]} z^{[b_i-d>=3]} in the algebra with z^2=z (Boolean OR, not cancellation). The coefficient of x^g y^j z^h counts precisely the children with g deletions, j exhausted fibres and triple bit h; class index is 2 min(3,r-s+j)+h. This is a disjoint refinement, so the old estimator embeds by assigning both refined probabilities the old probability. For arbitrary probabilities, the uncovered probability is the product of independent nonselection probabilities to these exact counts. The preceding Harris orbit bound applies unchanged, because the class function is invariant under label permutation and each parent uses independent uniform greedy repair tie coins. Take the min of union and Harris repair estimates separately by child orbit. Therefore the expected missing word mass gives a valid limiting lower bound. Explicit small deletion vector checks validate the Boolean convolution. For the first four previous parameter rows, coarsen the exact refined counts and reproduce both previous directed numerators, then use 12 approximate coordinate sweeps minimizing the independent union estimator (not Harris itself) and certify each point using BigInt directed rounding at scale 10^30, p denominator 10^12. Only report strict improvements. No global optimum, exact density, or literature priority claim. Input markdown files at worker head c51252f82b0e90281fd0212b1cb93b32dcfc8ea1: occupancy-support-stratified-selection.md and occupancy-harris-repair-deduplication.md. Numerical counts in this replay are exact JS integers as bounded by binom(k,g) for k<=26.

```js
function replay(old,harris){
 const S=10n**30n,P=10n**12n,T=10n**18n,ceil=(a,b)=>(a+b-1n)/b,fac=[1n];for(let i=1;i<=60;i++)fac.push(fac[i-1]*BigInt(i));
 const fall=(a,b)=>fac[a]/fac[a-b],choose=(a,b)=>fall(a,b)/fac[b];
 function parts(k,fn){function rec(n,a,v){if(!n){fn(v);return}for(let b=a;b<=n;b++)rec(n-b,b,[...v,b])}rec(k,1,[])}
 function orbit(a,q){let d=1n,run=0,last=0,ff=1n;for(let i=0;i<a.length;i++)ff*=BigInt(q-i);for(let b of a){if(b===last)run++;else{d*=fac[run];run=1;last=b}}d*=fac[run];if(ff%d)throw Error("orbit");return ff/d}
 function words(a,k){return fac[k]/a.reduce((v,b)=>v*fac[b],1n)}
 function repair(a,g){let c=[],m=1n,R=1n;for(let i=0;i<a.length;){let b=a[i],j=i+1;while(j<a.length&&a[j]===b)j++;let n=j-i,e=Math.min(n,Math.floor(g/b));g-=e*b;R*=fac[b]**BigInt(e);let t=g>0&&e<n?g:0;if(t){R*=fall(b,t);g=0;}m*=choose(n,e)*BigInt(t?n-e:1);if(t)c.push(b-t);for(let l=e+Number(t>0);l<n;l++)c.push(b);i=j;}if(g)throw Error("repair");return {c:c.sort((a,b)=>a-b),m,R}}
 const cls=(r,s,h)=>2*Math.min(3,r-s)+h;
 function counts(a,g,r){let w=2*(g+1),c=Array((g+1)*w).fill(0);c[0]=1;for(let b of a){let d=Array(c.length).fill(0);for(let i=0;i<=g;i++)for(let j=0;j<=i;j++)for(let h=0;h<2;h++){let v=c[i*w+2*j+h];if(v)for(let x=0;x<=Math.min(b,g-i);x++)d[(i+x)*w+2*(j+Number(x===b))+(h|Number(b-x>=3))]+=v}c=d}let n=Array(8).fill(0);for(let j=0;j<=g;j++)for(let h=0;h<2;h++)if(c[g*w+2*j+h])n[cls(r,a.length-j,h)]+=c[g*w+2*j+h];return n}
 function power(a,e,up){let v=S;while(e){if(e&1n)v=up?ceil(v*a,S):v*a/S;e>>=1n;if(e)a=up?ceil(a*a,S):a*a/S}return v}
 let checks=0,vectors=0;for(let k=4;k<=12;k++)parts(k,a=>{for(let g=1;g<=k-3;g++){let n=Array(8).fill(0);function rec(i,l,s,h){if(i===a.length){if(!l){n[cls(k-g,s,h)]++;vectors++}return}for(let x=0;x<=Math.min(a[i],l);x++)rec(i+1,l-x,s+Number(x<a[i]),h|Number(a[i]-x>=3))}rec(0,g,0,0);if(String(n)!==String(counts(a,g,k-g)))throw Error("explicit");checks++}});
 let results=[];
 for(let ix=0;ix<4;ix++){
 const row=old.results[ix],prev=harris.results[ix],{r,g,q}=row,k=r+g,D=fall(k,g)*BigInt(q)**BigInt(r),dr=BigInt(q)**BigInt(r),child=Array(8).fill(0n),cs=new Map(),parents=[],groups=new Map();let parentMass=0n;
 parts(r,a=>{if(a.length>q)return;let o=orbit(a,q),w=words(a,r)*o,t=cls(r,a.length,Number(a.at(-1)>=3));cs.set(a.join(","),{o,w,t});child[t]+=w});
 parts(k,a=>{if(a.length>q)return;let o=orbit(a,q),w=words(a,k)*o;parentMass+=w;let {c,m,R}=repair(a,g),C=cs.get(c.join(",")),n=counts(a,g,r);if(!C||!n[C.t]||o*m%C.o||w*R!==fall(k,g)*o*words(c,r))throw Error("incidence");let L=o*m/C.o;parents.push({C,n,w:w*R,m,L});let key=n.join(",");if(groups.has(key))groups.get(key).w+=w*R;else groups.set(key,{n,w:w*R})});
 if(parentMass!==BigInt(q)**BigInt(k)||child.reduce((a,b)=>a+b,0n)!==dr)throw Error("mass");
 function evaluate(pp,coarse){let z=pp.map(p=>S*(P-p)/P),N=z.length,cache=Array.from({length:N},()=>new Map());for(let C of cs.values()){C.prod=S;C.union=0n}let initial=0n,union=0n;for(let C of cs.values())initial+=fall(k,g)*C.w*(S-z[coarse?Math.floor(C.t/2):C.t]);
 for(let {C,n,w,m,L} of parents){let t=coarse?Math.floor(C.t/2):C.t,nn=coarse?Array.from({length:4},(_,i)=>n[2*i]+n[2*i+1]):n,v=S;for(let i=0;i<N;i++){if(!cache[i].has(nn[i]))cache[i].set(nn[i],power(z[i],BigInt(nn[i]),true));v=ceil(v*cache[i].get(nn[i]),S)}union+=w*v;C.union+=w*v;let cond=ceil(v*S,z[t]*m);if(cond>S)cond=S;C.prod=C.prod*power(S-cond,L,false)/S}
 let total=initial;for(let C of cs.values()){let t=coarse?Math.floor(C.t/2):C.t,repair=fall(k,g)*C.w*(z[t]-z[t]*C.prod/S);total+=repair<C.union?repair:C.union}return {total,union:initial+union}}
 let prior=evaluate(row.p.map(BigInt),true);if(prior.total!==BigInt(prev.upperNumerator)||prior.union!==BigInt(row.upperNumerator)||D*S!==BigInt(prev.upperDenominator))throw Error("baseline");
 let ps=Array.from({length:8},(_,i)=>Number(row.p[Math.floor(i/2)])/Number(P)),m=child.map(x=>Number(x)/Number(dr)),data=[...groups.values()].map(({n,w})=>({n,w:Number(w)/Number(D)}));
 function deriv(t,x){let z=m[t],l=ps.map((v,i)=>Math.log1p(-(i===t?x:v)));for(let {n,w} of data)if(n[t]){let a=-l[t];for(let i=0;i<8;i++)a+=n[i]*l[i];z-=w*n[t]*Math.exp(a)}return z}
 for(let sweep=0;sweep<12;sweep++)for(let t=0;t<8;t++)if(child[t]){let a=0,b=.1;if(deriv(t,a)>=0)ps[t]=a;else if(deriv(t,b)<=0)ps[t]=b;else{for(let i=0;i<32;i++){let mid=(a+b)/2;if(deriv(t,mid)<0)a=mid;else b=mid}ps[t]=(a+b)/2}}
 let pp=ps.map(x=>BigInt(Math.round(x*Number(P)))),out=evaluate(pp,false);
 results.push({r,g,q,types:parents.length,groups:groups.size,childMass:child.map(String),p:pp.map(String),upperNumerator:String(out.total),upperDenominator:String(D*S),unionNumerator:String(out.union),baselineNumerator:String(prior.total),lower18:String((D*S-out.total)*T/(D*S)),previousLower18:prev.lower18,strict:out.total<prior.total});
 }return {checks,vectors,results};
}
const fs=require('node:fs');const read=p=>JSON.parse(fs.readFileSync(p,'utf8').split('```json\n').at(-1).split('\n```')[0]);console.log(JSON.stringify(replay(read(process.argv[2]),read(process.argv[3])),null,2));
```

## Executed receipt
```json
{
  "checks": 1837,
  "vectors": 66750,
  "results": [
    {
      "r": 14,
      "g": 5,
      "q": 304,
      "types": 490,
      "groups": 344,
      "childMass": [
        "42487318792388112890375936231424000",
        "0",
        "13286412405867073103175980058624000",
        "0",
        "1501546607512374700016463499776000",
        "182005649395439357577753151488000",
        "78719924062734325823344628736000",
        "38496018507576205040735266656256"
      ],
      "p": [
        "2034568356",
        "2034527250",
        "2817819559",
        "2819140814",
        "3983910091",
        "3895338846",
        "6264323730",
        "7909809158"
      ],
      "upperNumerator": "191019866066641714833345913865408061993757600335189903536017308672000",
      "upperDenominator": "80337153479621152253713770583823650652160000000000000000000000000000000",
      "unionNumerator": "191059459501297656763116882377055219218251374847826656936810187765760",
      "baselineNumerator": "191050884641566631844888683358671892104242085920905789941198954496000",
      "lower18": "997622272413285130",
      "previousLower18": "997621886308306531",
      "strict": true
    },
    {
      "r": 14,
      "g": 6,
      "q": 320,
      "types": 627,
      "groups": 480,
      "childMass": [
        "88475477234412279338809756065792000",
        "0",
        "26225630059711783126487582416896000",
        "0",
        "2809888934969119620695098116096000",
        "340592598178075105538799771648000",
        "139512235523696233777928853504000",
        "68061008946176917090834776064000"
      ],
      "p": [
        "719477178",
        "719462521",
        "1052222506",
        "1052909531",
        "1572366629",
        "1537054207",
        "2707371244",
        "4231007549"
      ],
      "upperNumerator": "2799490873020888801839564994641308140138274556033190378731628380160000",
      "upperDenominator": "3294700647768494072691425280000000000000000000000000000000000000000000000",
      "unionNumerator": "2800410655786845688865572190612418574689701530677385222062501986304000",
      "baselineNumerator": "2802127818865479997091432045884871027741537256794661821984942161920000",
      "lower18": "999150304937440374",
      "previousLower18": "999149504577672825",
      "strict": true
    },
    {
      "r": 20,
      "g": 5,
      "q": 400,
      "types": 1958,
      "groups": 1083,
      "childMass": [
        "6783809036694315968887136223950112217646314291200000",
        "0",
        "3383001881816063081597259534253336801450917888000000",
        "0",
        "677485978950075460058089932906754621232971776000000",
        "53136155211770624318281563365235656567291904000000",
        "75094167547509656990678416469587100569171603200000",
        "22589057540265208148554329054973602533332537600000"
      ],
      "p": [
        "471230911",
        "471226312",
        "595655164",
        "595777668",
        "756293896",
        "748606131",
        "1117933041",
        "1417439512"
      ],
      "upperNumerator": "38974896995062333724436871987575570817403610547020256314666885377892474038968320000000",
      "upperDenominator": "70100463340486656000000000000000000000000000000000000000000000000000000000000000000000000",
      "unionNumerator": "38997812245018795514066254952781583609399117298137802504398510900024109825931548064000",
      "baselineNumerator": "39011894412956741665368799566038839807201336296844059254937065597080803564994560000000",
      "lower18": "999444013703507829",
      "previousLower18": "999443485926427174",
      "strict": true
    },
    {
      "r": 20,
      "g": 6,
      "q": 416,
      "types": 2436,
      "groups": 1606,
      "childMass": [
        "15147360260258519619164036390226833448472235212800000",
        "0",
        "7249366371408359515468934292551885025717190656000000",
        "0",
        "1393408360333516339028576566281957800169259008000000",
        "109286930222236575610084436571133945111314432000000",
        "147901388271166357045396434007732649716776368640000",
        "44330426049603438566292938317203472584062968754176"
      ],
      "p": [
        "127936259",
        "127935223",
        "168519339",
        "168542005",
        "222600589",
        "220599480",
        "379623764",
        "561049918"
      ],
      "upperNumerator": "612351419301858120721796583379829460184886619470778181818318785463173341768286208000000",
      "upperDenominator": "3993567436630358932858190645164834831391448130689565301145600000000000000000000000000000000",
      "unionNumerator": "613075650754614695609737250722818362603077668740355053512756837388305684483793135616000",
      "baselineNumerator": "614621188821595665753259990458061761152223328642581653961938051431983589437092659200000",
      "lower18": "999846665561801921",
      "previousLower18": "999846097205424883",
      "strict": true
    }
  ]
}
```
