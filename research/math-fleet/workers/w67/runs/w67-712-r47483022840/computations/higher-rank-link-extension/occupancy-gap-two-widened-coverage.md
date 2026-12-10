# Widened exact gap-two count coverage, 64 priority intervals

Disjoint repeated-fibre lower strand; root IN_PROGRESS. New certified d(16,14)>=919096376/10^9 and d(22,20)>=953145999/10^9. Retain the same q,p as the pinned previous certificate. For the first 40 positive-selection types ordered by mass, compute the exact gap-two multiplicity-class sum with directed downward arithmetic on 64 left endpoints. Reproduce the complete original 24-type 32-bin saving (not merely its rounded density) by accumulating every second 64-bin endpoint, and the original upper comparison U by accumulating every fourth endpoint for the 16-bin independent-parent upper bound. The previously credited exact-class saving on type i is W_i max(0,L32-U) for i<24 and zero otherwise. The new saving is W_i max(0,L64-U). Exclude the four already refined types in each pair entirely, preserving all their preceding stronger improvements; credit only the positive increment on the other types. The original exact-class 32-bin upper numerators are reproduced exactly and all prior selected-retention, absent-repair and later refined-type certificates are retained through the pinned latest numerator. No double counting. All 455 central, 4103 class, 6593 child and 16928 Boolean checks rerun. Two runs of the same code gave identical results. The whole preceding numerator is a dependency; no exact closed case, global optimum or Lean verdict.

Input blobs in CLI order: 03861eff2baa73e4eb662049bc66e309ff0bbfe5, d15b20a15ecd72aabf561ab49e04cd3d336219c3, 6caaa4a4fca3c59bd763ca4a7ccd0f1138b16d8b, de11cd207946ddf745c90c23a35c9eb035f5f42d. Extract code below as Node.js and pass the four immutable Markdown inputs in that order.

```js
function replay(input,selected,gap,latest) {
 const S=10n**30n,P=10n**9n,D=64,ceil=(a,b)=>(a+b-1n)/b;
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
  const [r,g,q]=row,lit=row[7],base=selected.results.find(x=>x.r===r&&x.g===g),old=latest.results.find(x=>x.r===r&&x.g===g),reference=gap.results.find(x=>x.r===r&&x.g===g),den=BigInt(q)**BigInt(r),rank=new Map(),cache=new Map();
  for(let a of parts(r)){if(a.length>q)continue;let t=key(a),W=w(a,r);rank.set(t,{a,t,w:W,W:W*labels(a,q),p:BigInt(lit[t])*S/P})}
  if([...rank.values()].reduce((v,a)=>v+a.W,0n)!==den)throw Error("mass");
  const get=(t,g)=>{let k=g+":"+t;if(!cache.has(k))cache.set(k,children(t,g));return cache.get(k)};
  const tested=[...rank.values()].filter(a=>a.p>0n).sort((a,b)=>a.W>b.W?-1:a.W<b.W?1:a.t<b.t?-1:1).slice(0,40);
  let delta=0n,extra=0n,states=0,improvedTypes=0,details=[];
  for(let a of tested){
   const A=[...a.a,...Array(q-a.a.length).fill(0)],{groups,singles,loops,pairs,all}=classes(A,get);
   if([...all.values()].reduce((x,y)=>x+y,0n)!==bin(q+1,2))throw Error("extension count");
   let oldSum=0n,newSum=0n,baseSum=0n;
   for(let j=0;j<D;j++){
    const f=c=>c.w<a.w?S-c.p:c.w===a.w?S-c.p*BigInt(j)/BigInt(D):S;
    function prob(H,up,central=false){let v=S;for(let [t,n0]of H){const c=rank.get(t),n=Number(n0-(central&&t===a.t?1n:0n));let z=pow(f(c),n,up);v=up?ceil(v*z,S):v*z/S;if(!v)break}return v}
    if(j%4===0){let z=S;for(let [t,n]of all)z=ceil(z*pow(S-prob(get(t,2),false,true),Number(n),true),S);oldSum+=z}
    const order=groups.map((_,i)=>i).sort((i,j)=>groups[i].m-groups[j].m),local=[],cross=[];
    for(let i=0;i<groups.length;i++){let m=groups[i].m,live=prob(singles[i],false),dead=S-prob(singles[i],true),loop=S-prob(loops[i],true),pair=S-prob(pairs[i][i],true);local[i]=[];
     for(let c=0;c<=m;c++){let z=bin(m,c)*(pow(live,c)*pow(dead,m-c)/S);z=z*pow(loop,c)/S;z=z*pow(pair,c*(c-1)/2)/S;local[i][c]=z}
     cross[i]=[];for(let h=0;h<i;h++){let v=S-prob(pairs[i][h],true),n=m*groups[h].m,arr=[S];for(let c=1;c<=n;c++)arr.push(arr[c-1]*v/S);cross[i][h]=arr}
    }
    const counts=Array(groups.length).fill(0);
    function sum(pos,weight){if(!weight)return 0n;if(pos===order.length){states++;return weight}let i=order[pos],out=0n;for(let c=0;c<local[i].length;c++){let z=weight*local[i][c]/S;if(!z)continue;for(let h=0;h<pos&&z;h++){let l=order[h];z=z*cross[Math.max(i,l)][Math.min(i,l)][c*counts[l]]/S}counts[i]=c;out+=sum(pos+1,z)}return out}
    const value=sum(0,S);if(value>S)throw Error("probability >1");newSum+=value;if(j%2===0)baseSum+=value;
   }
   const U=ceil(a.p*ceil(oldSum,16n),S),L=a.p*(newSum/64n)/S,L0=a.p*(baseSum/32n)/S;
   const i=tested.indexOf(a),previous=i<24&&L0>U?L0-U:0n,next=L>U?L-U:0n;
   delta+=a.W*previous;const skip=old.details.some(t=>t.type===a.t);const gain=!skip&&next>previous?a.W*(next-previous):0n;extra+=gain;if(gain>0n)improvedTypes++;details.push({type:a.t,index:i,skip,U:String(U),L32:String(L0),L64:String(L),gain:String(gain)});
  }
  if(BigInt(base.upperNumerator)-delta!==BigInt(reference.upperNumerator))throw Error('32-bin baseline mismatch '+r+' '+delta);const upper=BigInt(old.upperNumerator)-extra,oldUpper=BigInt(old.upperNumerator);
  if(BigInt(base.upperDenominator)!==den*S||BigInt(old.upperDenominator)!==den*S||upper<0n)throw Error("denominator");
  results.push({r,g,q,previous:old.lower,lower:Number((den*S-upper)*P/(den*S)),upperNumerator:String(upper),upperDenominator:String(den*S),reproduced32BinSaving:String(delta),additionalSavingNumerator:String(extra),testedTypes:tested.length,improvedTypes,nonzeroCountStates:states,details});
 }
 return {scale:String(S),priorityBins:D,centralChecks,classChecks,childChecks,probabilityChecks,results};
}

const fs=require("node:fs");
const docs=process.argv.slice(2).map(p=>fs.readFileSync(p,"utf8"));
const receipt=s=>JSON.parse(s.split("\x60\x60\x60json\n")[1].split("\n\x60\x60\x60")[0]);
const input=JSON.parse(docs[0].split("\n").find(x=>x.startsWith("const input=")).slice(12,-1));
console.log(JSON.stringify(replay(input,receipt(docs[3]),receipt(docs[1]),receipt(docs[2])),null,2));
```

## Executed receipt

```json
{
  "scale": "1000000000000000000000000000000",
  "priorityBins": 64,
  "centralChecks": 455,
  "classChecks": 4103,
  "childChecks": 6593,
  "probabilityChecks": 16928,
  "results": [
    {
      "r": 14,
      "g": 2,
      "q": 48,
      "previous": 919094845,
      "lower": 919096376,
      "upperNumerator": "27883372171953915735904633308272234381880877897119648",
      "upperDenominator": "344649238497994142121984000000000000000000000000000000",
      "reproduced32BinSaving": "59052663379823580116350260802601782417555149388800",
      "additionalSavingNumerator": "527815581430486998844563039593556531013151274240",
      "testedTypes": 40,
      "improvedTypes": 35,
      "nonzeroCountStates": 1021331,
      "details": [
        {
          "type": "2,1,1,1,1,1,1,1,1,1,1,1,1",
          "index": 0,
          "skip": true,
          "U": "229239737596851181346461345",
          "L32": "506967874982661649944221675",
          "L64": "563975397438251653919851849",
          "gain": "0"
        },
        {
          "type": "2,2,1,1,1,1,1,1,1,1,1,1",
          "index": 1,
          "skip": true,
          "U": "6083405085906295429772664",
          "L32": "56440781408866346756448151",
          "L64": "66364810608582659413016614",
          "gain": "0"
        },
        {
          "type": "1,1,1,1,1,1,1,1,1,1,1,1,1,1",
          "index": 2,
          "skip": true,
          "U": "1065078103682829085402711048",
          "L32": "1554971907046366139397551104",
          "L64": "1667510739114881878807669714",
          "gain": "0"
        },
        {
          "type": "2,2,2,1,1,1,1,1,1,1,1",
          "index": 3,
          "skip": true,
          "U": "412941617954220943796",
          "L32": "1061211110931659610855876",
          "L64": "1327370074235285952190245",
          "gain": "0"
        },
        {
          "type": "3,2,1,1,1,1,1,1,1,1,1",
          "index": 4,
          "skip": false,
          "U": "1110163697232640866062322",
          "L32": "25555853148696804257989861",
          "L64": "30330126540909981256125635",
          "gain": "86207147048212395204536901140326470840471552000"
        },
        {
          "type": "3,1,1,1,1,1,1,1,1,1,1,1",
          "index": 5,
          "skip": false,
          "U": "94673344364890435269001851",
          "L32": "286846075984128065529665601",
          "L64": "319953798003253724000702983",
          "gain": "402165047249052611937232430328875387512624742400"
        },
        {
          "type": "3,2,2,1,1,1,1,1,1,1",
          "index": 6,
          "skip": false,
          "U": "3204500683025763953",
          "L32": "309358791874167901520589",
          "L64": "391210780517431786267582",
          "gain": "700090415235301830082304697157787801339904000"
        },
        {
          "type": "2,2,2,2,1,1,1,1,1,1",
          "index": 7,
          "skip": false,
          "U": "344509130",
          "L32": "2058585103246858799324",
          "L64": "2686226063225619820542",
          "gain": "4697255975412134791672023746238860975616000"
        },
        {
          "type": "3,2,2,2,1,1,1,1,1",
          "index": 8,
          "skip": false,
          "U": "9",
          "L32": "280772162359993565534",
          "L64": "369790448850078046693",
          "gain": "136658786463423469998883357384737355776000"
        },
        {
          "type": "4,2,1,1,1,1,1,1,1,1",
          "index": 9,
          "skip": false,
          "U": "296371930846330080199162",
          "L32": "17582668615589315035361484",
          "L64": "21058128202137349056222337",
          "gain": "3715755697281036105317728368659222678101248000"
        },
        {
          "type": "4,1,1,1,1,1,1,1,1,1,1",
          "index": 10,
          "skip": false,
          "U": "80470882738974165321873267",
          "L32": "289551770715787632354869249",
          "L64": "324716687805563569599645509",
          "gain": "31747942874834352133906753696526524061005824000"
        },
        {
          "type": "3,3,1,1,1,1,1,1,1,1",
          "index": 11,
          "skip": false,
          "U": "37387270517950192096581",
          "L32": "6452510971587176956562872",
          "L64": "7669806127988588879495191",
          "gain": "867639957638667616738096696787219959527936000"
        },
        {
          "type": "2,2,2,2,2,1,1,1,1",
          "index": 12,
          "skip": false,
          "U": "1",
          "L32": "231809070050968598",
          "L64": "310568180333519168",
          "gain": "45340927375148819479032863967751680000"
        },
        {
          "type": "3,3,2,1,1,1,1,1,1",
          "index": 13,
          "skip": false,
          "U": "771622406735448",
          "L32": "55014049702743871262742",
          "L64": "69983846247153101673681",
          "gain": "7660426900380694614258115108063065311232000"
        },
        {
          "type": "4,2,2,1,1,1,1,1,1",
          "index": 14,
          "skip": false,
          "U": "6646118383043164",
          "L32": "109553044889156636955325",
          "L64": "139519937622996634045012",
          "gain": "11501117794326210539475565283483218632192000"
        },
        {
          "type": "3,2,2,2,2,1,1,1",
          "index": 15,
          "skip": false,
          "U": "1",
          "L32": "5973820001976875",
          "L64": "8147026323916806",
          "gain": "208515962282109062335186058250624000"
        },
        {
          "type": "3,3,2,2,1,1,1,1",
          "index": 16,
          "skip": false,
          "U": "1",
          "L32": "22870261104388003254",
          "L64": "30466096293975480894",
          "gain": "728809256582366075722684819287106560000"
        },
        {
          "type": "4,3,1,1,1,1,1,1,1",
          "index": 17,
          "skip": false,
          "U": "4770928911441360002615",
          "L32": "4366940523714630531897380",
          "L64": "5239660302643850115038421",
          "gain": "63798997355115644220049295820551133702144000"
        },
        {
          "type": "4,2,2,2,1,1,1,1",
          "index": 18,
          "skip": false,
          "U": "1",
          "L32": "35913773333636931890",
          "L64": "47625608079655529204",
          "gain": "561866691510252690086722297849676928000"
        },
        {
          "type": "5,1,1,1,1,1,1,1,1,1",
          "index": 19,
          "skip": false,
          "U": "60427445384455869541108139",
          "L32": "279530993783872000363695431",
          "L64": "315048185640682087165408901",
          "gain": "1687683532134545560572522004529727282957312000"
        },
        {
          "type": "5,2,1,1,1,1,1,1,1",
          "index": 20,
          "skip": false,
          "U": "50115425121100072963058",
          "L32": "11710793255905969583216802",
          "L64": "14149590170160664826973938",
          "gain": "106970967065582167231468244400868687734374400"
        },
        {
          "type": "4,3,2,1,1,1,1,1",
          "index": 21,
          "skip": false,
          "U": "39354371379",
          "L32": "17525377971252777082120",
          "L64": "22482300174376477507519",
          "gain": "190243768887850650450460871048601119078400"
        },
        {
          "type": "2,2,2,2,2,2,1,1",
          "index": 22,
          "skip": false,
          "U": "1",
          "L32": "669676827",
          "L64": "931242450",
          "gain": "3764525739857839918990828800"
        },
        {
          "type": "5,2,2,1,1,1,1,1",
          "index": 23,
          "skip": false,
          "U": "617767185543",
          "L32": "35668714787032391849533",
          "L64": "45750754011306254507012",
          "gain": "116082826893610022355098506594672036561920"
        },
        {
          "type": "3,3,3,1,1,1,1,1",
          "index": 24,
          "skip": false,
          "U": "26337843",
          "L32": "4284332562254684365955",
          "L64": "5421156479435868583200",
          "gain": "46235735183002012104389838802773830553600"
        },
        {
          "type": "3,3,2,2,2,1,1",
          "index": 25,
          "skip": false,
          "U": "1",
          "L32": "522515387454",
          "L64": "727213748389",
          "gain": "3403663102538527560411423744000"
        },
        {
          "type": "4,3,2,2,1,1,1",
          "index": 26,
          "skip": false,
          "U": "1",
          "L32": "1142959331851595364",
          "L64": "1541840001523000057",
          "gain": "7216453119642890220901901041072128000"
        },
        {
          "type": "5,3,1,1,1,1,1,1",
          "index": 27,
          "skip": false,
          "U": "205249529641811642083",
          "L32": "2638857673854009312310256",
          "L64": "3192777313584075693154768",
          "gain": "8168602976110673588753004250421738349926400"
        },
        {
          "type": "3,3,3,2,1,1,1",
          "index": 28,
          "skip": false,
          "U": "1",
          "L32": "559418072585472929",
          "L64": "752909661645854579",
          "gain": "1566191410904879476430698755753984000"
        },
        {
          "type": "6,1,1,1,1,1,1,1,1",
          "index": 29,
          "skip": false,
          "U": "45195051122111308235327594",
          "L32": "283141070939014483388769279",
          "L64": "320931281075280865121950455",
          "gain": "503933090271996900704695034769229663299225600"
        },
        {
          "type": "4,2,2,2,2,1,1",
          "index": 30,
          "skip": false,
          "U": "1",
          "L32": "657020771039",
          "L64": "912525203842",
          "gain": "1601624199213217350626783328000"
        },
        {
          "type": "4,4,1,1,1,1,1,1",
          "index": 31,
          "skip": false,
          "U": "238329359605430696287",
          "L32": "2784768306217900425959646",
          "L64": "3370399615572506446865285",
          "gain": "5389367287603671490278517791187481330803200"
        },
        {
          "type": "3,2,2,2,2,2,1",
          "index": 32,
          "skip": false,
          "U": "1",
          "L32": "0",
          "L64": "0",
          "gain": "0"
        },
        {
          "type": "6,2,1,1,1,1,1,1",
          "index": 33,
          "skip": false,
          "U": "3921521724901460044687",
          "L32": "7474479730975380550892580",
          "L64": "9111738612737216767381763",
          "gain": "11651756061072636739335635514098143372062720"
        },
        {
          "type": "5,2,2,2,1,1,1",
          "index": 34,
          "skip": false,
          "U": "1",
          "L32": "2116281013977297445",
          "L64": "2844357890921760919",
          "gain": "2662555823567665891727903427062476800"
        },
        {
          "type": "5,3,2,1,1,1,1",
          "index": 35,
          "skip": false,
          "U": "3443",
          "L32": "4426944180306905629732",
          "L64": "5733386327881448144367",
          "gain": "5366926997754477833110502607117202022400"
        },
        {
          "type": "4,3,3,1,1,1,1",
          "index": 36,
          "skip": false,
          "U": "1",
          "L32": "1233995408967352546359",
          "L64": "1579429754583140374284",
          "gain": "1232064802277333063682389234187283584000"
        },
        {
          "type": "4,4,2,1,1,1,1",
          "index": 37,
          "skip": false,
          "U": "1847",
          "L32": "3984755548888066966571",
          "L64": "5155982431200258031742",
          "gain": "3016518045298618731700660229257578720000"
        },
        {
          "type": "6,2,2,1,1,1,1",
          "index": 38,
          "skip": false,
          "U": "157610",
          "L32": "9542242280532398246554",
          "L64": "12349809993959736729864",
          "gain": "2890112617712436136367168150236965657600"
        },
        {
          "type": "4,3,2,2,2,1",
          "index": 39,
          "skip": false,
          "U": "1",
          "L32": "113188311",
          "L64": "167680847",
          "gain": "18686099277575957170944000"
        }
      ]
    },
    {
      "r": 20,
      "g": 2,
      "q": 88,
      "previous": 953145222,
      "lower": 953145999,
      "upperNumerator": "36341272105531272062501223018182507229983004037038769691235698610400",
      "upperDenominator": "775627936381895764407110123826159026176000000000000000000000000000000",
      "reproduced32BinSaving": "42707294912701211643351988847197090932356409022621323783229440000",
      "additionalSavingNumerator": "602438013886873854865759862475483264302474186718851628146688000",
      "testedTypes": 40,
      "improvedTypes": 36,
      "nonzeroCountStates": 2674617,
      "details": [
        {
          "type": "2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1",
          "index": 0,
          "skip": true,
          "U": "7413122944029572259514825",
          "L32": "27403322314022937654105470",
          "L64": "34377229289195105315038304",
          "gain": "0"
        },
        {
          "type": "2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1",
          "index": 1,
          "skip": true,
          "U": "131076917115532996325721093",
          "L32": "234117529898613680834164393",
          "L64": "269952169198926804711306226",
          "gain": "0"
        },
        {
          "type": "2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1",
          "index": 2,
          "skip": true,
          "U": "13901950367531793639428",
          "L32": "524893681597592549353849",
          "L64": "752128263732876186374681",
          "gain": "0"
        },
        {
          "type": "1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1",
          "index": 3,
          "skip": true,
          "U": "544096183552846219930996879",
          "L32": "745664434598815759721568430",
          "L64": "818817212060993378846368169",
          "gain": "0"
        },
        {
          "type": "2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1",
          "index": 4,
          "skip": false,
          "U": "6735796190185798",
          "L32": "607762965192078269676",
          "L64": "1021797376505271958480",
          "gain": "16588238058578779951290724767041426615324960995872768000000"
        },
        {
          "type": "3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1",
          "index": 5,
          "skip": false,
          "U": "3027379885884151752832766",
          "L32": "14800204076882586434679014",
          "L64": "18801100377456515267241657",
          "gain": "135282289395220338089473051931147690720457463078013553868800000"
        },
        {
          "type": "3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1",
          "index": 6,
          "skip": false,
          "U": "1797894120385306788095",
          "L32": "183516376205161172642612",
          "L64": "269273295496947593227062",
          "gain": "2114363375101424361593742156553796887068000080588390400000000"
        },
        {
          "type": "3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1",
          "index": 7,
          "skip": false,
          "U": "77893802023420786184648784",
          "L32": "153653168637552910300021226",
          "L64": "177773968607044569277650773",
          "gain": "425789352175307952925061115057885181800830671221889528627200000"
        },
        {
          "type": "3,2,2,2,1,1,1,1,1,1,1,1,1,1,1",
          "index": 8,
          "skip": false,
          "U": "27143023005959",
          "L32": "104032538728349546804",
          "L64": "179111112099046231634",
          "gain": "659290709265847321387061358608673019718322527109120000000"
        },
        {
          "type": "2,2,2,2,2,1,1,1,1,1,1,1,1,1,1",
          "index": 9,
          "skip": false,
          "U": "6",
          "L32": "28011042111144210",
          "L64": "52772234307094315",
          "gain": "179385131690497776247782985449176967704404076544000000"
        },
        {
          "type": "4,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1",
          "index": 10,
          "skip": false,
          "U": "1788791862730011054780270",
          "L32": "11283638583997570518487177",
          "L64": "14525041371226627977960056",
          "gain": "5708413463366369134565355680584996741015709245296955392000000"
        },
        {
          "type": "3,2,2,2,2,1,1,1,1,1,1,1,1,1",
          "index": 11,
          "skip": false,
          "U": "1",
          "L32": "2135204495186844",
          "L64": "4049461568524477",
          "gain": "3123432917871427529356482590170588305576744960000000"
        },
        {
          "type": "3,3,2,1,1,1,1,1,1,1,1,1,1,1,1",
          "index": 12,
          "skip": false,
          "U": "80917276639521560466",
          "L32": "40215620251687913459183",
          "L64": "60214371423538692147671",
          "gain": "29269315803814547593048398371325817552915458354511872000000"
        },
        {
          "type": "3,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1",
          "index": 13,
          "skip": false,
          "U": "619696577729850587406731",
          "L32": "5050623122099212166223404",
          "L64": "6470215973259961826567284",
          "gain": "1666690519712121108536050465587156394332585541709660160000000"
        },
        {
          "type": "4,2,2,1,1,1,1,1,1,1,1,1,1,1,1",
          "index": 14,
          "skip": false,
          "U": "241682436153512974260",
          "L32": "80044733343847449912729",
          "L64": "120061375772748969110228",
          "gain": "43924983162515483557237851250956604524561914781652992000000"
        },
        {
          "type": "4,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1",
          "index": 15,
          "skip": false,
          "U": "73686848615837436459378618",
          "L32": "153668869257176021176896030",
          "L64": "178717026556110436967733623",
          "gain": "26467288592662937676354839476027205258566441561660438118400000"
        },
        {
          "type": "2,2,2,2,2,2,1,1,1,1,1,1,1,1",
          "index": 16,
          "skip": false,
          "U": "1",
          "L32": "86412852304",
          "L64": "168153074631",
          "gain": "60017824726283443026829544880142846468608000000"
        },
        {
          "type": "3,3,2,2,1,1,1,1,1,1,1,1,1,1",
          "index": 17,
          "skip": false,
          "U": "10400534233",
          "L32": "11345711120906299227",
          "L64": "19877106204192425248",
          "gain": "5568163358966436131193319246899939726595876958208000000"
        },
        {
          "type": "4,2,2,2,1,1,1,1,1,1,1,1,1,1",
          "index": 18,
          "skip": false,
          "U": "33779710864",
          "L32": "19441345723436200893",
          "L64": "34010838849626314615",
          "gain": "4754516523499065583581364012040576462128650006528000000"
        },
        {
          "type": "3,2,2,2,2,2,1,1,1,1,1,1,1",
          "index": 19,
          "skip": false,
          "U": "1",
          "L32": "2819548813",
          "L64": "5458755657",
          "gain": "413405817980254135083206911213527340154880000"
        },
        {
          "type": "3,3,2,2,2,1,1,1,1,1,1,1,1",
          "index": 20,
          "skip": false,
          "U": "1",
          "L32": "109427079893426",
          "L64": "207710633445849",
          "gain": "12829294068252759257465717584509839504383180800000"
        },
        {
          "type": "4,3,2,1,1,1,1,1,1,1,1,1,1,1",
          "index": 21,
          "skip": false,
          "U": "5718105620541015466",
          "L32": "15708119193323880834117",
          "L64": "24052460233250957143171",
          "gain": "990196233593876997025767556693935459459720064057344000000"
        },
        {
          "type": "4,3,1,1,1,1,1,1,1,1,1,1,1,1,1",
          "index": 22,
          "skip": false,
          "U": "308221730165918403444760",
          "L32": "3662683874742534083916983",
          "L64": "4759814609439471944440450",
          "gain": "123516427739268560376817586047690552071186086684368896000000"
        },
        {
          "type": "5,2,1,1,1,1,1,1,1,1,1,1,1,1,1",
          "index": 23,
          "skip": false,
          "U": "940394497462022265726323",
          "L32": "8223575236434132676816017",
          "L64": "10736235511144862520975098",
          "gain": "169727168206823601995420721967679459016917787181837516800000"
        },
        {
          "type": "4,2,2,2,2,1,1,1,1,1,1,1,1",
          "index": 24,
          "skip": false,
          "U": "1",
          "L32": "160212188077400",
          "L64": "302734402860683",
          "gain": "14818865435119532926343238569237331297904435200000"
        },
        {
          "type": "5,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1",
          "index": 25,
          "skip": false,
          "U": "65930835313005387542839528",
          "L32": "147682046857895871218453340",
          "L64": "172632483446034526361590912",
          "gain": "5010975512748349197749494007922850359110326668767220203520000"
        },
        {
          "type": "4,3,2,2,1,1,1,1,1,1,1,1,1",
          "index": 26,
          "skip": false,
          "U": "1066932",
          "L32": "1815807853473263245",
          "L64": "3220776950569280555",
          "gain": "140139738995261151335807444187154033426478926233600000"
        },
        {
          "type": "2,2,2,2,2,2,2,1,1,1,1,1,1",
          "index": 27,
          "skip": false,
          "U": "1",
          "L32": "16064",
          "L64": "31983",
          "gain": "1252416507321364742966611092422492160000"
        },
        {
          "type": "5,2,2,1,1,1,1,1,1,1,1,1,1,1",
          "index": 28,
          "skip": false,
          "U": "19421357905728400409",
          "L32": "31928411072132096911748",
          "L64": "48956949642446164740118",
          "gain": "1742177936767404152887613167773840030999175189701427200000"
        },
        {
          "type": "3,3,3,1,1,1,1,1,1,1,1,1,1,1",
          "index": 29,
          "skip": false,
          "U": "381084198072537783",
          "L32": "3815160191667855959416",
          "L64": "5750210465571487819211",
          "gain": "151625298310970292647219570249495683314594349645824000000"
        },
        {
          "type": "3,3,3,2,1,1,1,1,1,1,1,1,1",
          "index": 30,
          "skip": false,
          "U": "55621",
          "L32": "615899207953857879",
          "L64": "1083212085970272086",
          "gain": "20947472728087147550054513792153062342161481728000000"
        },
        {
          "type": "3,3,2,2,2,2,1,1,1,1,1,1",
          "index": 31,
          "skip": false,
          "U": "1",
          "L32": "54220081",
          "L64": "104643264",
          "gain": "1258107150360066811457921771431722393600000"
        },
        {
          "type": "5,2,2,2,1,1,1,1,1,1,1,1,1",
          "index": 32,
          "skip": false,
          "U": "4429121",
          "L32": "3209275249825538751",
          "L64": "5682070461519562869",
          "gain": "49446694611306907702881221089975824215274276126720000"
        },
        {
          "type": "3,2,2,2,2,2,2,1,1,1,1,1",
          "index": 33,
          "skip": false,
          "U": "1",
          "L32": "0",
          "L64": "3",
          "gain": "14427384402492114315562829168640000"
        },
        {
          "type": "4,3,2,2,2,1,1,1,1,1,1,1",
          "index": 34,
          "skip": false,
          "U": "1",
          "L32": "6703685199431",
          "L64": "12653475018922",
          "gain": "86931689583478307842223649894962530809446400000"
        },
        {
          "type": "3,3,3,2,2,1,1,1,1,1,1,1",
          "index": 35,
          "skip": false,
          "U": "1",
          "L32": "3171691254854",
          "L64": "5982904794253",
          "gain": "27402434066725903858795203888501943939891200000"
        },
        {
          "type": "5,3,1,1,1,1,1,1,1,1,1,1,1,1",
          "index": 36,
          "skip": false,
          "U": "120177169025980242290626",
          "L32": "2396515625105979009324165",
          "L64": "3160467543286925843026718",
          "gain": "12026050801854636447835062510140468480051244741928550400000"
        },
        {
          "type": "4,2,2,2,2,2,1,1,1,1,1,1",
          "index": 37,
          "skip": false,
          "U": "1",
          "L32": "69308055",
          "L64": "132896934",
          "gain": "479338784575809887305923541328798945280000"
        },
        {
          "type": "5,3,2,1,1,1,1,1,1,1,1,1,1",
          "index": 38,
          "skip": false,
          "U": "173892009352863775",
          "L32": "5309975794303619789498",
          "L64": "8300591806244662196243",
          "gain": "28892864495874132976904393687663163961835908040491008000"
        },
        {
          "type": "4,3,3,1,1,1,1,1,1,1,1,1,1",
          "index": 39,
          "skip": false,
          "U": "8188886824009719",
          "L32": "1292860982744165293220",
          "L64": "1989218194346483146370",
          "gain": "5770188896454485248522283377802569665270658065530880000"
        }
      ]
    }
  ]
}
```
