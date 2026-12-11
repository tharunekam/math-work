# Fibre-count reoptimization with exact orbit-incidence dependence

W67 lower strand. For fixed rational selection probabilities and any integer q >= k, parent/child partition data, conditional request probabilities and tie multiplicities do not depend on q. A partition a of support s has orbit size (q)_s / D_a, D_a = product of factorials of multiplicities of equal positive parts. For a greedy repair b -> c, s_b >= s_c, so the number of eligible parents at a fixed labelled child is exactly L_b(q) = m_b D_c (q-s_c)_(s_b-s_c) / D_b, by orbit incidence double counting. This is integer for every q >= k; no assumption of independent parent requests. The Harris estimate is therefore evaluable at arbitrary q without recomputing deletion counts, and the old union bound remains available per orbit. For each of the four fixed probability vectors, scan q from max(k,floor(old q/4)) to 3 old q in steps of four, then refine near the best approximate point. Certify selected integers by the same directed arithmetic, compare exact rational ratios by cross multiplication and reproduce the previous exact Harris and union numerators before granting credit. No global optimum or comparison against every known construction is asserted. This is all-rank algebra; numerical receipt only for the four specified rows. Previous input blob 31c12d418297340646b3fbdaadac156d031f5c9f at e05c732b6eb7307eea7f26c51ea9cce6bbd4a3a4.

```js
function replay(prior){
 const S=10n**30n,P=10n**12n,T=10n**18n,ceil=(a,b)=>(a+b-1n)/b,fac=[1n];for(let i=1;i<=60;i++)fac.push(fac[i-1]*BigInt(i));
 const fall=(a,b)=>fac[a]/fac[a-b],choose=(a,b)=>fall(a,b)/fac[b];
 function parts(k,fn){function rec(n,a,v){if(!n){fn(v);return}for(let b=a;b<=n;b++)rec(n-b,b,[...v,b])}rec(k,1,[])}
 function symmetry(a){let d=1n,run=0,last=0;for(let b of a){if(b===last)run++;else{d*=fac[run];run=1;last=b}}return d*fac[run]}
 function words(a,k){return fac[k]/a.reduce((v,b)=>v*fac[b],1n)}
 function repair(a,g){let c=[],m=1n,R=1n;for(let i=0;i<a.length;){let b=a[i],j=i+1;while(j<a.length&&a[j]===b)j++;let n=j-i,e=Math.min(n,Math.floor(g/b));g-=e*b;R*=fac[b]**BigInt(e);let t=g>0&&e<n?g:0;if(t){R*=fall(b,t);g=0;}m*=choose(n,e)*BigInt(t?n-e:1);if(t)c.push(b-t);for(let l=e+Number(t>0);l<n;l++)c.push(b);i=j;}if(g)throw Error("repair");return {c:c.sort((a,b)=>a-b),m,R}}
 const cls=(r,s,h)=>3*Math.min(6,r-s)+Math.min(2,h);
 function counts(a,g,r){let w=3*(g+1),c=Array((g+1)*w).fill(0);c[0]=1;for(let b of a){let d=Array(c.length).fill(0);for(let i=0;i<=g;i++)for(let j=0;j<=i;j++)for(let h=0;h<3;h++){let v=c[i*w+3*j+h];if(v)for(let x=0;x<=Math.min(b,g-i);x++)d[(i+x)*w+3*(j+Number(x===b))+Math.min(2,h+Number(b-x>=3))]+=v}c=d}let n=Array(21).fill(0);for(let j=0;j<=g;j++)for(let h=0;h<3;h++)if(c[g*w+3*j+h])n[cls(r,a.length-j,h)]+=c[g*w+3*j+h];return n}
 function power(a,e,up){let v=S;while(e){if(e&1n)v=up?ceil(v*a,S):v*a/S;e>>=1n;if(e)a=up?ceil(a*a,S):a*a/S}return v}
 const results=[];
 for(const row of prior.results){
  const {r,g,q}=row,k=r+g,F=fall(k,g),cs=new Map(),parents=[],p=row.p.map(BigInt),z=p.map(v=>S*(P-v)/P),zf=p.map(v=>1-Number(v)/Number(P)),cache=z.map(()=>new Map());
  parts(r,a=>{cs.set(a.join(","),{s:a.length,d:symmetry(a),w:words(a,r),t:cls(r,a.length,a.filter(b=>b>=3).length)})});
  parts(k,a=>{let s=a.length,d=symmetry(a),w=words(a,k),{c,m,R}=repair(a,g),C=cs.get(c.join(",")),n=counts(a,g,r);if(!C||!n[C.t]||w*R!==F*C.w)throw Error("repair");let v=S,log=0;for(let i=0;i<21;i++){if(!cache[i].has(n[i]))cache[i].set(n[i],power(z[i],BigInt(n[i]),true));v=ceil(v*cache[i].get(n[i]),S);log+=n[i]*Math.log(zf[i])}let cond=ceil(v*S,z[C.t]*m);if(cond>S)cond=S;parents.push({s,d,w,C,m,R,v,cond,approxQ:Math.exp(log),approxCond:Math.min(1,Math.exp(log)/zf[C.t]/Number(m))})});
  let exactCount=0,approxCount=0;
  function falls(q){let f=[1n];for(let i=0;i<k;i++)f.push(f[i]*BigInt(q-i));return f}
  function exact(q){exactCount++;let ff=falls(q),dr=BigInt(q)**BigInt(r),D=F*dr,initial=0n,union=0n,pm=0n,cm=0n;
   for(let C of cs.values()){if(ff[C.s]%C.d)throw Error("child orbit");C.o=ff[C.s]/C.d;C.mass=C.o*C.w;C.prod=S;C.union=0n;cm+=C.mass;initial+=F*C.mass*(S-z[C.t])}
   for(let a of parents){if(ff[a.s]%a.d)throw Error("parent orbit");let o=ff[a.s]/a.d;pm+=o*a.w;let num=o*a.m;if(num%a.C.o)throw Error("incidence");let L=num/a.C.o;let add=o*a.w*a.R*a.v;union+=add;a.C.union+=add;a.C.prod=a.C.prod*power(S-a.cond,L,false)/S}
   if(pm!==BigInt(q)**BigInt(k)||cm!==dr)throw Error("mass");let total=initial;for(let C of cs.values()){let repair=F*C.mass*(z[C.t]-z[C.t]*C.prod/S);total+=repair<C.union?repair:C.union}return {q,total,union:initial+union,den:D*S}}
  function approx(q){approxCount++;let f=[1];for(let i=0;i<k;i++)f.push(f[i]*(q-i));let dr=q**r,total=0;for(let C of cs.values()){C.fo=f[C.s]/Number(C.d);C.fm=C.fo*Number(C.w)/dr;C.log=0;C.u=0;total+=C.fm*(1-zf[C.t])}for(let a of parents){let o=f[a.s]/Number(a.d),L=o*Number(a.m)/a.C.fo;a.C.log+=L*Math.log1p(-a.approxCond);a.C.u+=o*Number(a.w*a.R)/Number(F)/dr*a.approxQ}for(let C of cs.values())total+=Math.min(C.u,C.fm*zf[C.t]*(-Math.expm1(C.log)));return total}
  const baseline=exact(q);if(baseline.total!==BigInt(row.upperNumerator)||baseline.union!==BigInt(row.unionNumerator)||baseline.den!==BigInt(row.upperDenominator))throw Error("baseline "+r+","+g);
  let candidates=[];for(let x=Math.max(k,Math.floor(q/4));x<=q*3;x+=4)candidates.push([approx(x),x]);candidates.push([approx(q),q]);candidates.sort((a,b)=>a[0]-b[0]);let center=candidates[0][1],near=[];for(let x=Math.max(k,center-5);x<=center+5;x++)near.push([approx(x),x]);near.sort((a,b)=>a[0]-b[0]);
  let qs=[...new Set([q,...near.slice(0,5).map(a=>a[1]),...candidates.slice(0,3).map(a=>a[1])])],out=qs.map(x=>x===q?baseline:exact(x)),best=out.reduce((a,b)=>a.total*b.den<=b.total*a.den?a:b);
  results.push({r,g,oldQ:q,q:best.q,p:row.p,parents:parents.length,children:cs.size,approxCount,exactCount,exactCandidates:out.map(x=>({q:x.q,upperNumerator:String(x.total),upperDenominator:String(x.den)})),upperNumerator:String(best.total),upperDenominator:String(best.den),unionNumerator:String(best.union),lower18:String((best.den-best.total)*T/best.den),previousLower18:row.lower18,strict:best.total*baseline.den<baseline.total*best.den})
 }
 return {results};
}
const fs=require('node:fs'); const prior=JSON.parse(fs.readFileSync(process.argv[2],'utf8').split('```json\n').at(-1).split('\n```')[0]);console.log(JSON.stringify(replay(prior),null,2));
```

## Executed receipt
```json
{
  "results": [
    {
      "r": 14,
      "g": 5,
      "oldQ": 304,
      "q": 274,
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
      "parents": 490,
      "children": 135,
      "approxCount": 222,
      "exactCount": 7,
      "exactCandidates": [
        {
          "q": 304,
          "upperNumerator": "190924864860556758670826867394713664002161267949876157766707326976000",
          "upperDenominator": "80337153479621152253713770583823650652160000000000000000000000000000000"
        },
        {
          "q": 274,
          "upperNumerator": "44380640272952588218264790306761611083784534025224932146475667456000",
          "upperDenominator": "18758329000183740329889863210446537359360000000000000000000000000000000"
        },
        {
          "q": 275,
          "upperNumerator": "46702886582275812871633776444484634648773590897946665771996683520000",
          "upperDenominator": "19739856116053132778406143188476562500000000000000000000000000000000000"
        },
        {
          "q": 273,
          "upperNumerator": "42166417303231401146960801858362508553789990175241964698204085657600",
          "upperDenominator": "17822282678622327329566629974622643566240000000000000000000000000000000"
        },
        {
          "q": 276,
          "upperNumerator": "49138035060016833689831969242896051212737797047704638855346994688000",
          "upperDenominator": "20768896308308366824722763558388351631360000000000000000000000000000000"
        },
        {
          "q": 272,
          "upperNumerator": "40055534676003858915314264385691978602505633545849119987098001510400",
          "upperDenominator": "16929764838717937817146774862134341795840000000000000000000000000000000"
        },
        {
          "q": 280,
          "upperNumerator": "60112511329837792962525875356849191516709412756772317642068162560000",
          "upperDenominator": "25403801344590861444317184000000000000000000000000000000000000000000000"
        }
      ],
      "upperNumerator": "44380640272952588218264790306761611083784534025224932146475667456000",
      "upperDenominator": "18758329000183740329889863210446537359360000000000000000000000000000000",
      "unionNumerator": "44380680879199584920175930604804265966191402276717351686266904748800",
      "lower18": "997634083490458138",
      "previousLower18": "997623454944679014",
      "strict": true
    },
    {
      "r": 14,
      "g": 6,
      "oldQ": 320,
      "q": 298,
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
      "parents": 627,
      "children": 135,
      "approxCount": 233,
      "exactCount": 7,
      "exactCandidates": [
        {
          "q": 320,
          "upperNumerator": "2796329473069424433083318388443375845652656800768010140369474109440000",
          "upperDenominator": "3294700647768494072691425280000000000000000000000000000000000000000000000"
        },
        {
          "q": 298,
          "upperNumerator": "1028697588420953507271675288315560211711995707303721747955531042816000",
          "upperDenominator": "1215469210032566826453727069900223073484800000000000000000000000000000000"
        },
        {
          "q": 297,
          "upperNumerator": "981411946082336750879734750064589632667922572765883598642909217792000",
          "upperDenominator": "1159595590556695322603689084010576492956800000000000000000000000000000000"
        },
        {
          "q": 299,
          "upperNumerator": "1078103248552436619307081561121367961112962905280405602710829336576000",
          "upperDenominator": "1273834190243601280811992345732801185667200000000000000000000000000000000"
        },
        {
          "q": 296,
          "upperNumerator": "936161374411885041709023077310993441131694008736951145735080517632000",
          "upperDenominator": "1106114841611837150248128415034909078323200000000000000000000000000000000"
        },
        {
          "q": 300,
          "upperNumerator": "1129717161307115387115984362751740050181611979739803028153280819200000",
          "upperDenominator": "1334792724768000000000000000000000000000000000000000000000000000000000000"
        },
        {
          "q": 292,
          "upperNumerator": "773919621297663306438131651772938000114354491209368971340667899904000",
          "upperDenominator": "914273611701146454175509847337304116428800000000000000000000000000000000"
        }
      ],
      "upperNumerator": "1028697588420953507271675288315560211711995707303721747955531042816000",
      "upperDenominator": "1215469210032566826453727069900223073484800000000000000000000000000000000",
      "unionNumerator": "1028697929778468774566096916939346601279790870659955365115725024083200",
      "lower18": "999153662157848168",
      "previousLower18": "999151264478318118",
      "strict": true
    },
    {
      "r": 20,
      "g": 5,
      "oldQ": 400,
      "q": 370,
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
      "parents": 1958,
      "children": 627,
      "approxCount": 288,
      "exactCount": 7,
      "exactCandidates": [
        {
          "q": 400,
          "upperNumerator": "38890468549642080092901211872499811166091698045024896373482047345423769469176832000000",
          "upperDenominator": "70100463340486656000000000000000000000000000000000000000000000000000000000000000000000000"
        },
        {
          "q": 370,
          "upperNumerator": "8155982478691325648807505320270108264035074165348292299086166712689317013015552000000",
          "upperDenominator": "14741970686516488357786087964312845560000000000000000000000000000000000000000000000000000"
        },
        {
          "q": 369,
          "upperNumerator": "7726257942462620354468080922206475738116400251107931277624396445545781564030566400000",
          "upperDenominator": "13965239403765430862880655340854168572353732049477746535600000000000000000000000000000000"
        },
        {
          "q": 371,
          "upperNumerator": "8608400053210331476891646986310679930505954300225061809336131819879692489677363200000",
          "upperDenominator": "15559629598062392856799330501320281571830482504459769415600000000000000000000000000000000"
        },
        {
          "q": 368,
          "upperNumerator": "7318142266207560073556087581724698691258103637750617785801825899351574695545200640000",
          "upperDenominator": "13227489803571001441087268657575697091180525811721148825600000000000000000000000000000000"
        },
        {
          "q": 372,
          "upperNumerator": "9084646291314446217605246053064198985800738748509376059829656983133351599998136320000",
          "upperDenominator": "16420253576101395114036958877894615685054917746879994265600000000000000000000000000000000"
        },
        {
          "q": 364,
          "upperNumerator": "5881763902536423994998169908816722222152499014869772638730509098242927421392435200000",
          "upperDenominator": "10630378668045136312536788638454889651276722793480821145600000000000000000000000000000000"
        }
      ],
      "upperNumerator": "8155982478691325648807505320270108264035074165348292299086166712689317013015552000000",
      "upperDenominator": "14741970686516488357786087964312845560000000000000000000000000000000000000000000000000000",
      "unionNumerator": "8155985583095771582046937517208125737309963442542461635076511210342585819947543585600",
      "lower18": "999446750868515084",
      "previousLower18": "999445218095624471",
      "strict": true
    },
    {
      "r": 20,
      "g": 6,
      "oldQ": 416,
      "q": 395,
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
      "parents": 2436,
      "children": 627,
      "approxCount": 299,
      "exactCount": 8,
      "exactCandidates": [
        {
          "q": 416,
          "upperNumerator": "609542103824491517564356818083196463636079834446071392744257112849632078334268211200000",
          "upperDenominator": "3993567436630358932858190645164834831391448130689565301145600000000000000000000000000000000"
        },
        {
          "q": 395,
          "upperNumerator": "215995597106140205206466716492838461955427279522497788774993231317106690373859993600000",
          "upperDenominator": "1417216899670855017194319622956103495683899459838867187500000000000000000000000000000000000"
        },
        {
          "q": 396,
          "upperNumerator": "227199344966407706014932425262959860459813653409847482875797492392078559060271206400000",
          "upperDenominator": "1490727037669074131391604409196388731907639467729051294105600000000000000000000000000000000"
        },
        {
          "q": 394,
          "upperNumerator": "205319373026156579416336591931724469088583003830792491835266323956859320334442168320000",
          "upperDenominator": "1347158967686130666274423035136861137998138847109165193625600000000000000000000000000000000"
        },
        {
          "q": 397,
          "upperNumerator": "238955347039033519758636735288664606865587226158296809391022781705986877836340305920000",
          "upperDenominator": "1567850125839873283970540066481430705243625642067850580805600000000000000000000000000000000"
        },
        {
          "q": 393,
          "upperNumerator": "195146996441711363056814010173862659147547027318240807193266949892688530656202588160000",
          "upperDenominator": "1280399268734869789170574174703006279588304771430547426565600000000000000000000000000000000"
        },
        {
          "q": 392,
          "upperNumerator": "185455802490124814108012975935899959819111276787285880206212495490986456456126791680000",
          "upperDenominator": "1216790331895700961986970279069279627478426024274512419225600000000000000000000000000000000"
        },
        {
          "q": 400,
          "upperNumerator": "277800940649874349043544805631699402812680630647342484104122833715600740601724928000000",
          "upperDenominator": "1822612046852653056000000000000000000000000000000000000000000000000000000000000000000000000"
        }
      ],
      "upperNumerator": "215995597106140205206466716492838461955427279522497788774993231317106690373859993600000",
      "upperDenominator": "1417216899670855017194319622956103495683899459838867187500000000000000000000000000000000000",
      "unionNumerator": "215995888526586571451487287604176308666150878332898985083357341178367441710424096284000",
      "lower18": "999847591715032254",
      "previousLower18": "999847369021934232",
      "strict": true
    }
  ]
}
```
