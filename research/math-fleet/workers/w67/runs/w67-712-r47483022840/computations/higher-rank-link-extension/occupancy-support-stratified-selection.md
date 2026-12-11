# Support-stratified independent alteration for arbitrary rank and gap

W67 lower strand. Let r<k, g=k-r, q positive. A child occupancy c is a nonnegative integer q-vector of sum r. Its class is t=min(3,r-|supp(c)|), so the four classes have zero, one, two, or at least three collisions. More generally any deterministic partition of child occupancies is allowed. Select each child occupancy independently with class probability p_t in [0,1]. For each uncovered parent b of size k, add a cheapest deletion child, as in the pinned greedy repair theorem at 63ab8715c2fe2459b02d5abc4055fbffd4ce6ca9. The mass cost of repairing b is W_b R_b/((k)_g q^r), where W_b is the exact parent word count by partition type and R_b is the exact minimum product of falling factorials. For a parent with positive parts b_i, the number N_t of distinct child occupancies in class t is given by the coefficients of
    H_b(x,y)=prod_i (1+x+...+x^(b_i-1)+x^b_i y).
A deletion vector contributes one monomial; exponent of x counts deletions and exponent of y counts exhausted fibres. If parent support is s, then N_t=sum of [x^g y^j] H_b over j with min(3,r-s+j)=t. The exponent sum is the old distinct-child count. Let M_t count r-letter words whose child class is t. The expected initial missing density is sum M_t p_t/q^r. The probability that b is uncovered is exactly prod_t (1-p_t)^N_t by independence of the DISTINCT child occupancy selections. A union bound on repair costs therefore gives
    d(k,r) >= 1 - sum_t M_t p_t/q^r - sum_b W_b R_b prod_t(1-p_t)^N_t / ((k)_g q^r).
All parents are covered after repair, and equal-fibre blowup gives the limit. No independence of repair events is assumed. Constant probabilities reproduce the preceding estimator exactly. Each coordinate of the missing-density upper bound, holding the other coordinates fixed, is convex on [0,1]: each contribution is a nonnegative multiple of (1-p)^n with integer n>=0, plus a linear term. Thus coordinate minimization is one-dimensional convex optimization; it is NOT a joint convexity or global optimum claim. The replay uses five numerical coordinate sweeps on [0,0.1], rounds to denominator 10^12, and certifies each selected point by directed integer arithmetic at scale 10^30. No reliance on floating point for the inequalities. The proof applies to arbitrary q and ranks; the numerical DP uses small exact JS integers for counts at the six specific parameters, with counts bounded by binom(k,g)<2^53. Full word masses and repair products use BigInt. Grouping identical count vectors only adds exact weights. Previous six directed numerators reproduced exactly. No global best or literature priority claim, no exact density, no kernel proof or root solution.

Replay input: preceding markdown at bd825dea8a9176f5d11765cbe3b0c18fb434157b, blob cc223ed22b8d8aa4cb3644aa114a7b243efbb4b9; extract its final JSON code block.

```js
function replay(old){
 const S=10n**30n,P=10n**12n,T=10n**18n,ceil=(a,b)=>(a+b-1n)/b,fac=[1n];for(let i=1;i<=60;i++)fac.push(fac[i-1]*BigInt(i));
 const fall=(a,b)=>fac[a]/fac[a-b];
 function parts(k,fn){function rec(n,a,v){if(!n){fn(v);return}for(let b=a;b<=n;b++)rec(n-b,b,[...v,b])}rec(k,1,[])}
 function weight(a,k,q){let d=1n,run=0,last=0,ff=1n;for(let i=0;i<a.length;i++)ff*=BigInt(q-i);for(let b of a){d*=fac[b];if(b===last)run++;else{d*=fac[run];run=1;last=b}}d*=fac[run];let w=ff*fac[k];if(w%d)throw Error("weight");return w/d}
 function greedy(a,g){let c=1n;for(let b of a){let j=Math.min(b,g);c*=fall(b,j);g-=j;if(!g)break}return c}
 const cls=(r,s)=>Math.min(3,r-s);
 function counts(a,g,r){let c=Array.from({length:g+1},()=>Array(g+1).fill(0));c[0][0]=1;for(const b of a){let d=Array.from({length:g+1},()=>Array(g+1).fill(0));for(let i=0;i<=g;i++)for(let j=0;j<=i;j++)if(c[i][j])for(let x=0;x<=Math.min(b,g-i);x++)d[i+x][j+Number(x===b)]+=c[i][j];c=d}let n=[0,0,0,0];for(let j=0;j<=g;j++)if(c[g][j]){let t=cls(r,a.length-j);if(t<0)throw Error("support");n[t]+=c[g][j]}return n}
 function upPow(a,e){let v=S;while(e){if(e%2)v=ceil(v*a,S);e=Math.floor(e/2);if(e)a=ceil(a*a,S)}return v}
 let explicitCases=0,explicitVectors=0;
 for(let k=4;k<=12;k++)parts(k,a=>{for(let g=1;g<=k-3;g++){let n=[0,0,0,0];function rec(i,l,s){if(i===a.length){if(!l){n[cls(k-g,s)]++;explicitVectors++}return}for(let j=0;j<=Math.min(a[i],l);j++)rec(i+1,l-j,s+Number(j<a[i]))}rec(0,g,0);if(String(n)!==String(counts(a,g,k-g)))throw Error("count mismatch");explicitCases++}});
 let results=[];
 for(const row of old.results){
  const {r,g,q}=row,k=r+g,p=BigInt(row.p),D=fall(k,g)*BigInt(q)**BigInt(r),dr=BigInt(q)**BigInt(r);let child=[0n,0n,0n,0n],mass=0n,types=0,groups=new Map();
  parts(r,a=>{if(a.length<=q)child[cls(r,a.length)]+=weight(a,r,q)});
  if(child.reduce((a,b)=>a+b,0n)!==dr)throw Error("child mass");
  parts(k,a=>{if(a.length>q)return;let w=weight(a,k,q);mass+=w;types++;let n=counts(a,g,r),key=n.join(","),c=w*greedy(a,g);if(groups.has(key))groups.get(key).w+=c;else groups.set(key,{n,w:c})});
  if(mass!==BigInt(q)**BigInt(k))throw Error("parent mass");
  let base=D*S*p/P,cache=new Map();
  for(const {n,w} of groups.values()){let N=n.reduce((a,b)=>a+b,0);if(!cache.has(N))cache.set(N,upPow(S*(P-p)/P,N));base+=w*cache.get(N)}
  if(base!==BigInt(row.upperNumerator)||D*S!==BigInt(row.upperDenominator))throw Error("baseline");
  const data=[...groups.values()].map(({n,w})=>({n,w:Number(w)/Number(D)})), m=child.map(x=>Number(x)/Number(dr)), ps=Array(4).fill(Number(p)/Number(P));
  function deriv(t,x){let z=m[t],l=ps.map((v,i)=>Math.log1p(-(i===t?x:v)));for(const {n,w} of data)if(n[t])z-=w*n[t]*Math.exp(n[0]*l[0]+n[1]*l[1]+n[2]*l[2]+n[3]*l[3]-l[t]);return z}
  for(let sweep=0;sweep<5;sweep++)for(let t=0;t<4;t++){let a=0,b=.1;if(deriv(t,a)>=0)ps[t]=a;else if(deriv(t,b)<=0)ps[t]=b;else{for(let it=0;it<28;it++){let mid=(a+b)/2;if(deriv(t,mid)<0)a=mid;else b=mid}ps[t]=(a+b)/2}}
  let pp=ps.map(x=>BigInt(Math.round(x*Number(P)))),num=0n;
  for(let t=0;t<4;t++)num+=fall(k,g)*child[t]*pp[t]*S/P;
  let caches=Array.from({length:4},()=>new Map());
  for(const {n,w} of groups.values()){let v=S;for(let t=0;t<4;t++){let c=caches[t];if(!c.has(n[t]))c.set(n[t],upPow(S*(P-pp[t])/P,n[t]));v=ceil(v*c.get(n[t]),S)}num+=w*v}
  if(num>=base)throw Error("no improvement");
  results.push({r,g,q,types,groups:groups.size,childMass:child.map(String),p:pp.map(String),upperNumerator:String(num),upperDenominator:String(D*S),baselineNumerator:String(base),lower18:String((D*S-num)*T/(D*S)),previousLower18:row.lower18});
 }
 return {explicitCases,explicitVectors,results};
}
const fs=require('node:fs');const old=JSON.parse(fs.readFileSync(process.argv[2],'utf8').split('```json\n').at(-1).split('\n```')[0]);console.log(JSON.stringify(replay(old),null,2));
```

## Executed receipt
```json
{
  "explicitCases": 1837,
  "explicitVectors": 66750,
  "results": [
    {
      "r": 14,
      "g": 5,
      "q": 304,
      "types": 490,
      "groups": 338,
      "childMass": [
        "42487318792388112890375936231424000",
        "13286412405867073103175980058624000",
        "1683552256907814057594216651264000",
        "117215942570310530864079895392256"
      ],
      "p": [
        "2034527250",
        "2819140814",
        "3955051489",
        "7234262116"
      ],
      "upperNumerator": "191130051168275486123741604777119879606852705548857510063060352289280",
      "upperDenominator": "80337153479621152253713770583823650652160000000000000000000000000000000",
      "baselineNumerator": "373365725109646153345408729272785118623610701559735377729243259486720",
      "lower18": "997620900879731085",
      "previousLower18": "995352514883361450"
    },
    {
      "r": 14,
      "g": 6,
      "q": 320,
      "types": 627,
      "groups": 472,
      "childMass": [
        "88475477234412279338809756065792000",
        "26225630059711783126487582416896000",
        "3150481533147194726233897887744000",
        "207573244469873150868763629568000"
      ],
      "p": [
        "719462521",
        "1052909531",
        "1558365487",
        "3780103289"
      ],
      "upperNumerator": "2804122915327314073684495835402370130570684373428598858681015012352000",
      "upperDenominator": "3294700647768494072691425280000000000000000000000000000000000000000000000",
      "baselineNumerator": "7814098508902324578329160037411548785496316625191398836203533706752000",
      "lower18": "999148899030560924",
      "previousLower18": "997628282704774764"
    },
    {
      "r": 20,
      "g": 5,
      "q": 400,
      "types": 1958,
      "groups": 1076,
      "childMass": [
        "6783809036694315968887136223950112217646314291200000",
        "3383001881816063081597259534253336801450917888000000",
        "730622134161846084376371496271990277800263680000000",
        "97683225087774865139232745524560703102504140800000"
      ],
      "p": [
        "471226312",
        "595777668",
        "754318200",
        "1268091984"
      ],
      "upperNumerator": "39058226146747974108134666954398815462553917795946859701590852406491002033720829024000",
      "upperDenominator": "70100463340486656000000000000000000000000000000000000000000000000000000000000000000000000",
      "baselineNumerator": "68296253219259657698808665553694503542825999383943533590961988015266650704292476064000",
      "lower18": "999442824993081182",
      "previousLower18": "999025737492097073"
    },
    {
      "r": 20,
      "g": 6,
      "q": 416,
      "types": 2436,
      "groups": 1602,
      "childMass": [
        "15147360260258519619164036390226833448472235212800000",
        "7249366371408359515468934292551885025717190656000000",
        "1502695290555752914638661002853091745280573440000000",
        "192231814320769795611689372324936122300839337394176"
      ],
      "p": [
        "127935223",
        "168542005",
        "222278945",
        "495322235"
      ],
      "upperNumerator": "615833214596934008334324875488453841491707343234325860294110145864274186323188101683200",
      "upperDenominator": "3993567436630358932858190645164834831391448130689565301145600000000000000000000000000000000",
      "baselineNumerator": "1490727845441324948166949170547842984982670818503142834921296716972131327626076874572800",
      "lower18": "999845793710919139",
      "previousLower18": "999626717748204810"
    },
    {
      "r": 32,
      "g": 5,
      "q": 592,
      "types": 21637,
      "groups": 6182,
      "childMass": [
        "22069636599549991761897090038100010417478433540815327450124835352410000392129085440000000",
        "19512548579994288616579245381279153595488953718795726230413401666301889829761187840000000",
        "7898762992791282313650851110749123564010208133498269959820371670967402021833932800000000",
        "2314860162080647190453904341606936336119615995779372145631609400996629841284361340583936"
      ],
      "p": [
        "61920099",
        "71966089",
        "83298050",
        "125007518"
      ],
      "upperNumerator": "202021953801112441820419630122134549640572058645951017174820336252479785765296594330941409384091793852608844260702717021440",
      "upperDenominator": "2709316495865642716702493972126012267765680218333889899243093371408563489090677541551633114071040000000000000000000000000000000",
      "baselineNumerator": "300364321032176074963505049191255534676316078249906325285811504443853960654732530400272303213665344572955518650673044247040",
      "lower18": "999925434346961902",
      "previousLower18": "999889136495684234"
    },
    {
      "r": 32,
      "g": 6,
      "q": 608,
      "types": 26015,
      "groups": 10827,
      "childMass": [
        "53007773903952719778341910135439459336616567006493842357271870878892909674385899520000000",
        "45566474621075474887448158452648131422810775104369056861710308415824754243492904960000000",
        "17934901343070364250682449909995588060016351792809620131555527966436213824212172800000000",
        "5085519657780204591421856396541427808165784944247882306445724456176534051061797262196736"
      ],
      "p": [
        "11489727",
        "13727508",
        "16327389",
        "31340681"
      ],
      "upperNumerator": "3468436639231311774814485633370536815740531975609924388951003597348970623987639234523492699872435811052781655573429196784640",
      "upperDenominator": "241692547580188207718210892560496350627507205846256134504097927624918635762863612238666883682795520000000000000000000000000000000",
      "baselineNumerator": "6657364224272258172985872222533247394654986363211934738958592332581427831398111254531237286856301996473329261805440762726400",
      "lower18": "999985649385246019",
      "previousLower18": "999972455235831946"
    }
  ]
}
```
