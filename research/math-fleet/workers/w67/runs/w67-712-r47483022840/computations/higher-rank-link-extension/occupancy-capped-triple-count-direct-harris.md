# Capped retained-triple-count refinement and direct Harris optimization

W67 lower strand. Refine the prior class (collision count capped at 3, presence of a retained triple) to (collision count capped at 6, number of retained fibres of size at least three capped at 2). In the parent deletion polynomial replace Boolean OR by truncated addition on {0,1,2}, i.e. z^i z^j=z^min(2,i+j). Associativity follows from min(2,min(2,a+b)+c)=min(2,a+b+c); hence convolution counts each deletion vector exactly once, jointly with total deletions and exhausted fibres. The coarsening maps to the previous 8 classes by (c,h) -> (min(3,c),1[h>0]), so the old probability assignment embeds. The orbit-based Harris and union estimators remain valid because the new class is invariant under fibre permutations. Use the prior exact greedy repair and independent tie coins. No new assumption of independence of parent events.

For each fixed fibre count q, evaluate the previous exact directed numerators with coarsened counts, then compare the embedded, union-warm-start, and directly optimized Harris estimators. Direct optimization uses floating point log1p/expm1 and local coordinate ternary searches; no convexity or global optimum asserted. Only the exact directed BigInt upper missing-density numerators establish strict gains. The numerical count arrays are exact JS integers for these k<=26. The replay is deterministic; input previous proof/receipt blob 11dd12fb712ac39029596b204ac3677a0721cc56 at fd466af598169e0d3e6c2ef15c9c3518428f5616.

```js
function replay(previous){
 const S=10n**30n,P=10n**12n,T=10n**18n,ceil=(a,b)=>(a+b-1n)/b,fac=[1n];for(let i=1;i<=60;i++)fac.push(fac[i-1]*BigInt(i));
 const fall=(a,b)=>fac[a]/fac[a-b],choose=(a,b)=>fall(a,b)/fac[b],N=21;
 function parts(k,fn){function rec(n,a,v){if(!n){fn(v);return}for(let b=a;b<=n;b++)rec(n-b,b,[...v,b])}rec(k,1,[])}
 function orbit(a,q){let d=1n,run=0,last=0,ff=1n;for(let i=0;i<a.length;i++)ff*=BigInt(q-i);for(let b of a){if(b===last)run++;else{d*=fac[run];run=1;last=b}}d*=fac[run];if(ff%d)throw Error("orbit");return ff/d}
 function words(a,k){return fac[k]/a.reduce((v,b)=>v*fac[b],1n)}
 function repair(a,g){let c=[],m=1n,R=1n;for(let i=0;i<a.length;){let b=a[i],j=i+1;while(j<a.length&&a[j]===b)j++;let n=j-i,e=Math.min(n,Math.floor(g/b));g-=e*b;R*=fac[b]**BigInt(e);let t=g>0&&e<n?g:0;if(t){R*=fall(b,t);g=0;}m*=choose(n,e)*BigInt(t?n-e:1);if(t)c.push(b-t);for(let l=e+Number(t>0);l<n;l++)c.push(b);i=j;}if(g)throw Error("repair");return {c:c.sort((a,b)=>a-b),m,R}}
 const cls=(r,s,h)=>3*Math.min(6,r-s)+Math.min(2,h);
 const coarse=t=>2*Math.min(3,Math.floor(t/3))+Number(t%3>0);
 function counts(a,g,r){let w=3*(g+1),c=Array((g+1)*w).fill(0);c[0]=1;for(let b of a){let d=Array(c.length).fill(0);for(let i=0;i<=g;i++)for(let j=0;j<=i;j++)for(let h=0;h<3;h++){let v=c[i*w+3*j+h];if(v)for(let x=0;x<=Math.min(b,g-i);x++)d[(i+x)*w+3*(j+Number(x===b))+Math.min(2,h+Number(b-x>=3))]+=v}c=d}let n=Array(N).fill(0);for(let j=0;j<=g;j++)for(let h=0;h<3;h++)if(c[g*w+3*j+h])n[cls(r,a.length-j,h)]+=c[g*w+3*j+h];return n}
 function power(a,e,up){let v=S;while(e){if(e&1n)v=up?ceil(v*a,S):v*a/S;e>>=1n;if(e)a=up?ceil(a*a,S):a*a/S}return v}
 let checks=0,vectors=0;for(let k=4;k<=12;k++)parts(k,a=>{for(let g=1;g<=k-3;g++){let n=Array(N).fill(0);function rec(i,l,s,h){if(i===a.length){if(!l){n[cls(k-g,s,h)]++;vectors++}return}for(let x=0;x<=Math.min(a[i],l);x++)rec(i+1,l-x,s+Number(x<a[i]),h+Number(a[i]-x>=3))}rec(0,g,0,0);if(String(n)!==String(counts(a,g,k-g)))throw Error("explicit");checks++}});
 let results=[];
 for(const row of previous.results){
 const {r,g,q}=row,k=r+g,D=fall(k,g)*BigInt(q)**BigInt(r),dr=BigInt(q)**BigInt(r),child=Array(N).fill(0n),cs=new Map(),parents=[],groups=new Map();let parentMass=0n;
 parts(r,a=>{if(a.length>q)return;let o=orbit(a,q),w=words(a,r)*o,t=cls(r,a.length,a.filter(b=>b>=3).length);cs.set(a.join(","),{o,w,t,wi:Number(w)/Number(dr)});child[t]+=w});
 parts(k,a=>{if(a.length>q)return;let o=orbit(a,q),w=words(a,k)*o;parentMass+=w;let {c,m,R}=repair(a,g),C=cs.get(c.join(",")),n=counts(a,g,r);if(!C||!n[C.t]||o*m%C.o||w*R!==fall(k,g)*o*words(c,r))throw Error("incidence");let L=o*m/C.o,nn=Array(8).fill(0);n.forEach((v,t)=>nn[coarse(t)]+=v);let nz=n.flatMap((v,t)=>v?[[t,v]]:[]);parents.push({C,n,nn,nz,w:w*R,m,L,wi:Number(w*R)/Number(D),mi:Number(m),Li:Number(L)});let key=n.join(",");if(groups.has(key))groups.get(key).w+=w*R;else groups.set(key,{n,nz,w:w*R})});
 if(parentMass!==BigInt(q)**BigInt(k)||child.reduce((a,b)=>a+b,0n)!==dr)throw Error("mass");
 function exact(pp,old){let z=pp.map(p=>S*(P-p)/P),len=z.length,cache=Array.from({length:len},()=>new Map());for(let C of cs.values()){C.prod=S;C.union=0n}let initial=0n,union=0n;for(let C of cs.values())initial+=fall(k,g)*C.w*(S-z[old?coarse(C.t):C.t]);
 for(let {C,n,nn,w,m,L} of parents){let t=old?coarse(C.t):C.t,a=old?nn:n,v=S;for(let i=0;i<len;i++){if(!cache[i].has(a[i]))cache[i].set(a[i],power(z[i],BigInt(a[i]),true));v=ceil(v*cache[i].get(a[i]),S)}union+=w*v;C.union+=w*v;let cond=ceil(v*S,z[t]*m);if(cond>S)cond=S;C.prod=C.prod*power(S-cond,L,false)/S}
 let total=initial;for(let C of cs.values()){let t=old?coarse(C.t):C.t,repair=fall(k,g)*C.w*(z[t]-z[t]*C.prod/S);total+=repair<C.union?repair:C.union}return {total,union:initial+union}}
 let prior=exact(row.p.map(BigInt),true);if(prior.total!==BigInt(row.upperNumerator)||prior.union!==BigInt(row.unionNumerator)||D*S!==BigInt(row.upperDenominator))throw Error("baseline "+r+","+g);
 let base=Array.from({length:N},(_,i)=>BigInt(row.p[coarse(i)])),ps=base.map(x=>Number(x)/Number(P)),mass=child.map(x=>Number(x)/Number(dr)),active=mass.flatMap((v,t)=>v?[t]:[]),data=[...groups.values()].map(({nz,w})=>({nz,w:Number(w)/Number(D)}));
 let exactBase=exact(base,false);
 let evals=0;
 function approximate(){evals++;let l=ps.map(v=>Math.log1p(-v)),init=0;for(let C of cs.values()){C.log=0;C.u=0;init+=C.wi*ps[C.t]}for(let a of parents){let log=0;for(let [t,n] of a.nz)log+=n*l[t];let v=Math.exp(log);a.C.u+=a.wi*v;let cond=Math.min(1,Math.exp(log-l[a.C.t])/a.mi);a.C.log+=a.Li*Math.log1p(-cond)}let total=init;for(let C of cs.values())total+=Math.min(C.u,C.wi*(1-ps[C.t])*(-Math.expm1(C.log)));return total}
 const oldApprox=approximate();
 // First use exact union derivative in floating point to obtain a warm start.
 function deriv(t,x){let z=mass[t],l=ps.map((v,i)=>Math.log1p(-(i===t?x:v)));for(let {nz,w} of data){let nt=0,a=-l[t];for(let [i,n] of nz){a+=n*l[i];if(i===t)nt=n}if(nt)z-=w*nt*Math.exp(a)}return z}
 for(let sweep=0;sweep<8;sweep++)for(let t of active){let a=0,b=.1;if(deriv(t,a)>=0)ps[t]=a;else if(deriv(t,b)<=0)ps[t]=b;else{for(let i=0;i<30;i++){let mid=(a+b)/2;if(deriv(t,mid)<0)a=mid;else b=mid}ps[t]=(a+b)/2}}
 let candidates=[{name:"embedded",p:base,out:exactBase},{name:"union",p:ps.map(x=>BigInt(Math.round(x*Number(P))))}];candidates[1].out=exact(candidates[1].p,false);
 // Direct approximate Harris objective. Keep current point if a local search is worse.
 if(approximate()>oldApprox)ps=base.map(x=>Number(x)/Number(P));
 for(let sweep=0;sweep<5;sweep++)for(let t of active){let orig=ps[t],best=approximate(),bestX=orig,a=0,b=Math.min(.2,Math.max(.02,orig*4));for(let i=0;i<28;i++){let x=a+(b-a)/3,y=b-(b-a)/3;ps[t]=x;let fx=approximate();ps[t]=y;let fy=approximate();if(fx<best){best=fx;bestX=x}if(fy<best){best=fy;bestX=y}if(fx<=fy)b=y;else a=x}ps[t]=0;let f0=approximate();if(f0<best){bestX=0;}ps[t]=bestX}
 let p=ps.map(x=>BigInt(Math.round(x*Number(P))));candidates.push({name:"direct-Harris",p,out:exact(p,false)});let winner=candidates.reduce((a,b)=>a.out.total<=b.out.total?a:b),out=winner.out;
 results.push({r,g,q,types:parents.length,classes:active.length,groups:groups.size,evaluations:evals,p:winner.p.map(String),winner:winner.name,candidateNumerators:candidates.map(x=>[x.name,String(x.out.total)]),upperNumerator:String(out.total),upperDenominator:String(D*S),unionNumerator:String(out.union),baselineNumerator:String(prior.total),lower18:String((D*S-out.total)*T/(D*S)),previousLower18:row.lower18,strict:out.total<prior.total});
 }
 return {checks,vectors,results};
}
const fs=require('node:fs');const previous=JSON.parse(fs.readFileSync(process.argv[2],'utf8').split('```json\n').at(-1).split('\n```')[0]);console.log(JSON.stringify(replay(previous),null,2));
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
      "classes": 15,
      "groups": 468,
      "evaluations": 4352,
      "p": [
        "2034595190",
        "2034527250",
        "2034527250",
        "2817023079",
        "2819140814",
        "2819140814",
        "4001992215",
        "3925016779",
        "3895338846",
        "5861354609",
        "5724825213",
        "7909809158",
        "8906576710",
        "8643541721",
        "8473361937",
        "14148748985",
        "13564293375",
        "13293699914",
        "20906192895",
        "22197898129",
        "22394352576"
      ],
      "winner": "direct-Harris",
      "candidateNumerators": [
        [
          "embedded",
          "191019866066641714833345913865408061993757600335189903536017308672000"
        ],
        [
          "union",
          "190924865001262293134283819695607979108704470271935426827804773888000"
        ],
        [
          "direct-Harris",
          "190924864860556758670826867394713664002161267949876157766707326976000"
        ]
      ],
      "upperNumerator": "190924864860556758670826867394713664002161267949876157766707326976000",
      "upperDenominator": "80337153479621152253713770583823650652160000000000000000000000000000000",
      "unionNumerator": "190925341374754187900737148204598212078619306520284364604202036433920",
      "baselineNumerator": "191019866066641714833345913865408061993757600335189903536017308672000",
      "lower18": "997623454944679014",
      "previousLower18": "997622272413285130",
      "strict": true
    },
    {
      "r": 14,
      "g": 6,
      "q": 320,
      "types": 627,
      "classes": 15,
      "groups": 619,
      "evaluations": 4352,
      "p": [
        "719494326",
        "719462521",
        "719462521",
        "1051757066",
        "1052909531",
        "1052909531",
        "1582866581",
        "1550171385",
        "1537054207",
        "2465408123",
        "2404312078",
        "4231007549",
        "4001281523",
        "3876594282",
        "3798784586",
        "6827895932",
        "6521504637",
        "6397821276",
        "10075901749",
        "11470596449",
        "11699379255"
      ],
      "winner": "direct-Harris",
      "candidateNumerators": [
        [
          "embedded",
          "2799490873020888801839564994641308140138274556033190378731628380160000"
        ],
        [
          "union",
          "2796329477555277057839877451649951890110587510237704782416595271680000"
        ],
        [
          "direct-Harris",
          "2796329473069424433083318388443375845652656800768010140369474109440000"
        ]
      ],
      "upperNumerator": "2796329473069424433083318388443375845652656800768010140369474109440000",
      "upperDenominator": "3294700647768494072691425280000000000000000000000000000000000000000000000",
      "unionNumerator": "2796331539589168354058218266993945030478910125699199936550679107072000",
      "baselineNumerator": "2799490873020888801839564994641308140138274556033190378731628380160000",
      "lower18": "999151264478318118",
      "previousLower18": "999150304937440374",
      "strict": true
    },
    {
      "r": 20,
      "g": 5,
      "q": 400,
      "types": 1958,
      "classes": 15,
      "groups": 1476,
      "evaluations": 4352,
      "p": [
        "471244985",
        "471226312",
        "471226312",
        "595350889",
        "595777668",
        "595777668",
        "761649711",
        "753958104",
        "748606131",
        "988230528",
        "976854364",
        "1417439512",
        "1302890208",
        "1285532446",
        "1271616140",
        "1746567094",
        "1717313397",
        "1694090583",
        "2459620158",
        "2440272498",
        "2479229457"
      ],
      "winner": "direct-Harris",
      "candidateNumerators": [
        [
          "embedded",
          "38974896995062333724436871987575570817403610547020256314666885377892474038968320000000"
        ],
        [
          "union",
          "38890469360835956533292458481576415188223686177463903995873605491735394915611648000000"
        ],
        [
          "direct-Harris",
          "38890468549642080092901211872499811166091698045024896373482047345423769469176832000000"
        ]
      ],
      "upperNumerator": "38890468549642080092901211872499811166091698045024896373482047345423769469176832000000",
      "upperDenominator": "70100463340486656000000000000000000000000000000000000000000000000000000000000000000000000",
      "unionNumerator": "38890491665484758497224405205091114838151261341032364698717508560450167185692920512000",
      "baselineNumerator": "38974896995062333724436871987575570817403610547020256314666885377892474038968320000000",
      "lower18": "999445218095624471",
      "previousLower18": "999444013703507829",
      "strict": true
    },
    {
      "r": 20,
      "g": 6,
      "q": 416,
      "types": 2436,
      "classes": 15,
      "groups": 2049,
      "evaluations": 4352,
      "p": [
        "127943093",
        "127935223",
        "127935223",
        "168379908",
        "168542005",
        "168542005",
        "224816287",
        "222308980",
        "220599480",
        "305054226",
        "301188778",
        "561049918",
        "421561220",
        "415413894",
        "410586612",
        "593343139",
        "582378170",
        "573721361",
        "886829643",
        "881438565",
        "903593133"
      ],
      "winner": "direct-Harris",
      "candidateNumerators": [
        [
          "embedded",
          "612351419301858120721796583379829460184886619470778181818318785463173341768286208000000"
        ],
        [
          "union",
          "609542198295551688416060377211271573296018051683452331092835816981106434646104473600000"
        ],
        [
          "direct-Harris",
          "609542103824491517564356818083196463636079834446071392744257112849632078334268211200000"
        ]
      ],
      "upperNumerator": "609542103824491517564356818083196463636079834446071392744257112849632078334268211200000",
      "upperDenominator": "3993567436630358932858190645164834831391448130689565301145600000000000000000000000000000000",
      "unionNumerator": "609542795842564778432088062210041724053221020020091218946008461051798191289449467084800",
      "baselineNumerator": "612351419301858120721796583379829460184886619470778181818318785463173341768286208000000",
      "lower18": "999847369021934232",
      "previousLower18": "999846665561801921",
      "strict": true
    }
  ]
}
```
