# Remaining widened-roster termwise priority certificates (64 bins)

Disjoint W67 repeated-fibre lower construction. Root IN_PROGRESS. Apply the already proved order-two logarithmic-mean lower certificate to all remaining 64-bin widened-roster types, excluding the original skip flags (the four pre-widening stronger types) and the eight types per pair refined in the latest 512-bin receipt. No other prior savings are removed. The same q,p are used. Reproduce each selected type's old 64-bin left-sum integral exactly, including zero cases. For each type credit only W[max(0,new-U)-max(0,old-U)] when positive; U is the pinned earlier independent-parent upper comparison. For each interval take max(the same left-sum contribution, sum of termwise rational log means). This cannot decrease the certified integral; no claim that the new cap-error theorem contributes to these numeric gains. The latest whole numerator and widened U values remain pinned dependencies. No full root or Lean proof.

Input Git blobs in CLI order: 03861eff2baa73e4eb662049bc66e309ff0bbfe5, 5c291571dad7564ffe058880ae42c9167b064d98, af52c4573accd5500e871d85b9b5ecbd1a6096ae. The replay checks all previously credited 64-bin values on the new roster exactly before incrementing the latest numerator.

```js
function replay(input,widened,latest){
const S=10n**30n,P=10n**9n,D=64,fac=[1n];for(let i=1;i<=100;i++)fac.push(fac[i-1]*BigInt(i));
const bin=(n,k)=>fac[n]/fac[k]/fac[n-k],key=a=>a.filter(x=>x>0).sort((a,b)=>b-a).join(","),parse=t=>t?t.split(",").map(Number):[],add=(m,k,n=1n)=>m.set(k,(m.get(k)||0n)+n);
const hist=a=>{let m=new Map();for(let v of a)add(m,v);return [...m].map(([v,n])=>[v,Number(n)])},w=(a,r)=>fac[r]/a.reduce((x,v)=>x*fac[v],1n);
function labels(a,q){let v=fac[q]/fac[q-a.length];for(let [,m]of hist(a))v/=fac[m];return v}
function children(t,g){let a=parse(t),m=new Map();for(let i=0;i<a.length;i++){if(g===1||a[i]>=2){let b=a.slice();b[i]-=g;add(m,key(b))}if(g===2)for(let j=i+1;j<a.length;j++){let b=a.slice();b[i]--;b[j]--;add(m,key(b))}}return m}
function minus(h,...subs){let m=new Map(h);for(let sub of subs)for(let [t,n]of sub){let z=(m.get(t)||0n)-n;if(z<0n)throw Error("negative class");if(z)m.set(t,z);else m.delete(t)}return m}
const ceil=(a,b)=>(a+b-1n)/b,mul=(a,b,up)=>up?ceil(a*b,S):a*b/S;
function pow(a,n,up=false){let v=S;for(;n;n=Math.floor(n/2)){if(n%2)v=mul(v,a,up);if(n>=2)a=mul(a,a,up)}return v}
function classes(A,get){let central=new Map([[key(A),1n]]),groups=hist(A).map(([v,m])=>({v,m,idx:A.map((x,i)=>x===v?i:-1).filter(i=>i>=0)}));const ext=(i,j)=>{let b=A.slice();b[i]++;if(j!==undefined)b[j]++;return key(b)};
const single=groups.map(g=>minus(get(ext(g.idx[0]),1),central)),loop=[],pair=groups.map(()=>[]);
for(let i=0;i<groups.length;i++){let g=groups[i],v=g.idx[0];loop[i]=minus(get(ext(v,v),2),central,single[i]);for(let j=0;j<=i;j++){let h=groups[j];if(i===j&&g.m<2){pair[i][j]=null;continue}let u=i===j?g.idx[1]:h.idx[0];pair[i][j]=minus(get(ext(v,u),2),central,single[i],single[j])}}return {groups,single,loop,pair};}
let states=0,pairs=0;
function evalTerms(z,rank,f){let {groups,single,loop,pair}=z;function prob(H,u){let v=S;for(let [t,n]of H){v=mul(v,pow(f(rank.get(t)),Number(n),u),u);if(!v)break}return v}
let order=groups.map((_,i)=>i).sort((i,j)=>groups[i].m-groups[j].m),local=[],cross=[];
for(let i of order){let m=groups[i].m,live=prob(single[i],false),dead=S-prob(single[i],true),l=S-prob(loop[i],true),pa=pair[i][i]?S-prob(pair[i][i],true):S;local[i]=[];
for(let c=0;c<=m;c++){let v=bin(m,c)*mul(pow(live,c),pow(dead,m-c),false);v=mul(v,pow(l,c),false);v=mul(v,pow(pa,c*(c-1)/2),false);local[i][c]=v}
cross[i]=[];for(let h of order.filter(h=>h<i)){let v=S-prob(pair[i][h],true),n=m*groups[h].m,arr=[S];for(let c=1;c<=n;c++)arr.push(mul(arr[c-1],v,false));cross[i][h]=arr}}
let counts=Array(groups.length).fill(0),terms=new Map();
function sum(pos,weight,index){if(!weight)return 0n;if(pos===order.length){states++;terms.set(index,weight);return weight}let i=order[pos],out=0n;for(let c=0;c<local[i].length;c++){let v=mul(weight,local[i][c],false);if(!v)continue;for(let h=0;h<pos&&v;h++){let l=order[h];v=mul(v,cross[Math.max(i,l)][Math.min(i,l)][c*counts[l]],false)}counts[i]=c;out+=sum(pos+1,v,index*local[i].length+c)}return out}
let total=sum(0,S,0);if(total>S)throw Error("lower probability >1");return {total,terms};}
function mean(a,b){if(!a||!b)return 0n;const s=a+b,d=a-b,v=s*s-d*d;return 15n*s*s*s*v/(2n*(15n*s*s*v+5n*d*d*v+3n*d*d*d*d))}
let results=[];
for(let prev of latest.results){let row=input.find(x=>x[0]===prev.r&&x[1]===prev.g),[r,g,q]=row,lit=row[7],den=BigInt(q)**BigInt(r),rank=new Map(),cache=new Map();for(let [t,p]of Object.entries(lit)){let a=parse(t),W=w(a,r);rank.set(t,{a,t,w:W,W:W*labels(a,q),p:BigInt(p)*S/P})}const get=(t,g)=>{let k=g+":"+t;if(!cache.has(k))cache.set(k,children(t,g));return cache.get(k)};
let roster=widened.results.find(x=>x.r===r&&x.g===g).details.filter(x=>!x.skip&&!prev.details.some(t=>t.type===x.type));
let saving=0n,details=[],start=states,startPairs=pairs;
for(let a0 of roster){let a=rank.get(a0.type),A=[...a.a,...Array(q-a.a.length).fill(0)],z=classes(A,get);
const val=j=>evalTerms(z,rank,c=>{if(c.w===a.w&&(c.p*BigInt(j))%BigInt(D))throw Error("nonexact priority");return c.w<a.w?S-c.p:c.w===a.w?S-c.p*BigInt(j)/BigInt(D):S});
let left=val(0),n=0n,base=0n,improved=0;
for(let j=0;j<D;j++){base+=left.total;let right=val(j+1),termSum=0n;for(let [k,x]of left.terms){let y=right.terms.get(k);if(y){pairs++;termSum+=mean(x,y)}}if(termSum>left.total)improved++;n+=termSum>left.total?termSum:left.total;left=right}
let candidate=a.p*(n/BigInt(D))/S,baseline=a.p*(base/BigInt(D))/S,U=BigInt(a0.U);
if(baseline!==BigInt(a0.L64))throw Error("baseline mismatch "+r+" "+a0.type+" "+baseline+" "+a0.L64);
let oldCredit=baseline>U?baseline-U:0n,newCredit=candidate>U?candidate-U:0n;
let delta=newCredit>oldCredit?a.W*(newCredit-oldCredit):0n;saving+=delta;details.push({type:a.t,index:a0.index,U:String(U),reproducedL64:String(baseline),candidate:String(candidate),saving:String(delta),improvedIntervals:improved})}
let upper=BigInt(prev.upperNumerator)-saving;if(BigInt(prev.upperDenominator)!==den*S||upper<0n)throw Error("denominator");results.push({r,g,q,previous:prev.lower,lower:Number((den*S-upper)*P/(den*S)),upperNumerator:String(upper),upperDenominator:String(den*S),saving:String(saving),details,states:states-start,pairedTerms:pairs-startPairs})}
return {scale:String(S),priorityBins:D,results};}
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
  "priorityBins": 64,
  "results": [
    {
      "r": 14,
      "g": 2,
      "q": 48,
      "previous": 919097994,
      "lower": 919098000,
      "upperNumerator": "27882812607011325615403654907384719596413990301686688",
      "upperDenominator": "344649238497994142121984000000000000000000000000000000",
      "saving": "2057070429388354260618107886536854164905333760",
      "details": [
        {
          "type": "2,2,2,2,2,1,1,1,1",
          "index": 12,
          "U": "1",
          "reproducedL64": "310568180333519168",
          "candidate": "405472849790481466",
          "saving": "54635783847395685866930631629348352000",
          "improvedIntervals": 44
        },
        {
          "type": "3,3,2,1,1,1,1,1,1",
          "index": 13,
          "U": "771622406735448",
          "reproducedL64": "69983846247153101673681",
          "candidate": "87290618528585732164417",
          "saving": "8856317021420248762242992068906231431168000",
          "improvedIntervals": 51
        },
        {
          "type": "4,2,2,1,1,1,1,1,1",
          "index": 14,
          "U": "6646118383043164",
          "reproducedL64": "139519937622996634045012",
          "candidate": "174173865925003513528450",
          "saving": "13299974574522533104974674865124647287808000",
          "improvedIntervals": 51
        },
        {
          "type": "3,2,2,2,2,1,1,1",
          "index": 15,
          "U": "1",
          "reproducedL64": "8147026323916806",
          "candidate": "10800152402392407",
          "saving": "254563559715426653708901286706304000",
          "improvedIntervals": 41
        },
        {
          "type": "3,3,2,2,1,1,1,1",
          "index": 16,
          "U": "1",
          "reproducedL64": "30466096293975480894",
          "candidate": "39576166904614128003",
          "saving": "874097926486606549837002748271953536000",
          "improvedIntervals": 47
        },
        {
          "type": "4,3,1,1,1,1,1,1,1",
          "index": 17,
          "U": "4770928911441360002615",
          "reproducedL64": "5239660302643850115038421",
          "candidate": "6202094807834593811078461",
          "saving": "70357470901454408244126400517041842831360000",
          "improvedIntervals": 53
        },
        {
          "type": "4,2,2,2,1,1,1,1",
          "index": 18,
          "U": "1",
          "reproducedL64": "47625608079655529204",
          "candidate": "61621730082885141658",
          "saving": "671453699139820951362993150388430208000",
          "improvedIntervals": 47
        },
        {
          "type": "5,1,1,1,1,1,1,1,1,1",
          "index": 19,
          "U": "60427445384455869541108139",
          "reproducedL64": "315048185640682087165408901",
          "candidate": "352256006462420401899236615",
          "saving": "1768017773494676043635071490709199925975654400",
          "improvedIntervals": 54
        },
        {
          "type": "5,2,1,1,1,1,1,1,1",
          "index": 20,
          "U": "50115425121100072963058",
          "reproducedL64": "14149590170160664826973938",
          "candidate": "16851712696893292146463195",
          "saving": "118521004403770870991647253963219387327692800",
          "improvedIntervals": 53
        },
        {
          "type": "4,3,2,1,1,1,1,1",
          "index": 21,
          "U": "39354371379",
          "reproducedL64": "22482300174376477507519",
          "candidate": "28255011183122999642795",
          "saving": "221553265111213269276651838118318831001600",
          "improvedIntervals": 50
        },
        {
          "type": "2,2,2,2,2,2,1,1",
          "index": 22,
          "U": "1",
          "reproducedL64": "931242450",
          "candidate": "1255689924",
          "saving": "4669538959654714567796774400",
          "improvedIntervals": 29
        },
        {
          "type": "5,2,2,1,1,1,1,1",
          "index": 23,
          "U": "617767185543",
          "reproducedL64": "45750754011306254507012",
          "candidate": "57484378818215083837432",
          "saving": "135098892892183357885838614361775499161600",
          "improvedIntervals": 50
        },
        {
          "type": "3,3,3,1,1,1,1,1",
          "index": 24,
          "U": "26337843",
          "reproducedL64": "5421156479435868583200",
          "candidate": "6731990055911745851782",
          "saving": "11179783195860311838283699449773979033600",
          "improvedIntervals": 50
        },
        {
          "type": "3,3,2,2,2,1,1",
          "index": 25,
          "U": "1",
          "reproducedL64": "727213748389",
          "candidate": "981154340198",
          "saving": "1188547692467351750667124992000",
          "improvedIntervals": 35
        },
        {
          "type": "4,3,2,2,1,1,1",
          "index": 26,
          "U": "1",
          "reproducedL64": "1541840001523000057",
          "candidate": "2024866428284979856",
          "saving": "2260764775095536682300159826106112000",
          "improvedIntervals": 45
        },
        {
          "type": "5,3,1,1,1,1,1,1",
          "index": 27,
          "U": "205249529641811642083",
          "reproducedL64": "3192777313584075693154768",
          "candidate": "3808176785336852024825451",
          "saving": "1574578069217533174264732120370688027371520",
          "improvedIntervals": 52
        },
        {
          "type": "3,3,3,2,1,1,1",
          "index": 28,
          "U": "1",
          "reproducedL64": "752909661645854579",
          "candidate": "986902799701978112",
          "saving": "486749024090170730310742756660224000",
          "improvedIntervals": 45
        },
        {
          "type": "6,1,1,1,1,1,1,1,1",
          "index": 29,
          "U": "45195051122111308235327594",
          "reproducedL64": "320931281075280865121950455",
          "candidate": "360705415501130723935325621",
          "saving": "72690855596003765982374981575757896800153600",
          "improvedIntervals": 54
        },
        {
          "type": "4,2,2,2,2,1,1",
          "index": 30,
          "U": "1",
          "reproducedL64": "912525203842",
          "candidate": "1229024511661",
          "saving": "555505698147783830280785952000",
          "improvedIntervals": 35
        },
        {
          "type": "4,4,1,1,1,1,1,1",
          "index": 31,
          "U": "238329359605430696287",
          "reproducedL64": "3370399615572506446865285",
          "candidate": "4021169924607407224939391",
          "saving": "1040674293424562726508187793551754817830400",
          "improvedIntervals": 53
        },
        {
          "type": "3,2,2,2,2,2,1",
          "index": 32,
          "U": "1",
          "reproducedL64": "0",
          "candidate": "0",
          "saving": "0",
          "improvedIntervals": 0
        },
        {
          "type": "6,2,1,1,1,1,1,1",
          "index": 33,
          "U": "3921521724901460044687",
          "reproducedL64": "9111738612737216767381763",
          "candidate": "10940079724045499935083325",
          "saving": "2339022008513649343837778000739275312240640",
          "improvedIntervals": 53
        },
        {
          "type": "5,2,2,2,1,1,1",
          "index": 34,
          "U": "1",
          "reproducedL64": "2844357890921760919",
          "candidate": "3723341218800716066",
          "saving": "822801584122936364003766812770867200",
          "improvedIntervals": 45
        },
        {
          "type": "5,3,2,1,1,1,1",
          "index": 35,
          "U": "3443",
          "reproducedL64": "5733386327881448144367",
          "candidate": "7266777942273679607131",
          "saving": "1435382230112674521133697866926908006400",
          "improvedIntervals": 49
        },
        {
          "type": "4,3,3,1,1,1,1",
          "index": 36,
          "U": "1",
          "reproducedL64": "1579429754583140374284",
          "candidate": "1981434722598396674110",
          "saving": "313591769431332578037104478564987648000",
          "improvedIntervals": 49
        },
        {
          "type": "4,4,2,1,1,1,1",
          "index": 37,
          "U": "1847",
          "reproducedL64": "5155982431200258031742",
          "candidate": "6529764776349277919887",
          "saving": "803734165069679157667066996412850720000",
          "improvedIntervals": 49
        },
        {
          "type": "6,2,2,1,1,1,1",
          "index": 38,
          "U": "157610",
          "reproducedL64": "12349809993959736729864",
          "candidate": "15641669702488720708983",
          "saving": "770363696608449731869321248406311513600",
          "improvedIntervals": 49
        },
        {
          "type": "4,3,2,2,2,1",
          "index": 39,
          "U": "1",
          "reproducedL64": "167680847",
          "candidate": "238418004",
          "saving": "7882841540025848043648000",
          "improvedIntervals": 25
        }
      ],
      "states": 578663,
      "pairedTerms": 561233
    },
    {
      "r": 20,
      "g": 2,
      "q": 88,
      "previous": 953146795,
      "lower": 953146835,
      "upperNumerator": "36340623075433203572461491588035417223152011023338195199432492978400",
      "upperDenominator": "775627936381895764407110123826159026176000000000000000000000000000000",
      "saving": "31389223628939014821551819702394650507614793210381313196032000",
      "details": [
        {
          "type": "3,3,2,1,1,1,1,1,1,1,1,1,1,1,1",
          "index": 12,
          "U": "80917276639521560466",
          "reproducedL64": "60214371423538692147671",
          "candidate": "85554492519330876839235",
          "saving": "37086716089732982015893471255553385008849650441814016000000",
          "improvedIntervals": 32
        },
        {
          "type": "3,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1",
          "index": 13,
          "U": "619696577729850587406731",
          "reproducedL64": "6470215973259961826567284",
          "candidate": "8071562989478663268251885",
          "saving": "1880081241969271874434406973377260417631391928047378432000000",
          "improvedIntervals": 36
        },
        {
          "type": "4,2,2,1,1,1,1,1,1,1,1,1,1,1,1",
          "index": 14,
          "U": "241682436153512974260",
          "reproducedL64": "120061375772748969110228",
          "candidate": "170795440734134883641678",
          "saving": "55689153660361617661603983312930494418976033045401600000000",
          "improvedIntervals": 32
        },
        {
          "type": "4,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1",
          "index": 15,
          "U": "73686848615837436459378618",
          "reproducedL64": "178717026556110436967733623",
          "candidate": "205063329595469263868411171",
          "saving": "27838982228130910971311560262152794428873411375112005222400000",
          "improvedIntervals": 39
        },
        {
          "type": "2,2,2,2,2,2,1,1,1,1,1,1,1,1",
          "index": 16,
          "U": "1",
          "reproducedL64": "168153074631",
          "candidate": "296128902498",
          "saving": "93966355699347476469626110053424788576768000000",
          "improvedIntervals": 16
        },
        {
          "type": "3,3,2,2,1,1,1,1,1,1,1,1,1,1",
          "index": 17,
          "U": "10400534233",
          "reproducedL64": "19877106204192425248",
          "candidate": "32106048106100298863",
          "saving": "7981431589135214849892651495647260441834314731520000000",
          "improvedIntervals": 27
        },
        {
          "type": "4,2,2,2,1,1,1,1,1,1,1,1,1,1",
          "index": 18,
          "U": "33779710864",
          "reproducedL64": "34010838849626314615",
          "candidate": "54861673024341334316",
          "saving": "6804329756277889557553031714787041693312459495424000000",
          "improvedIntervals": 28
        },
        {
          "type": "3,2,2,2,2,2,1,1,1,1,1,1,1",
          "index": 19,
          "U": "1",
          "reproducedL64": "5458755657",
          "candidate": "9580698994",
          "saving": "645661919517492479521973635905344599818240000",
          "improvedIntervals": 14
        },
        {
          "type": "3,3,2,2,2,1,1,1,1,1,1,1,1",
          "index": 20,
          "U": "1",
          "reproducedL64": "207710633445849",
          "candidate": "358473849379961",
          "saving": "19679646919385620591193962096419243857883955200000",
          "improvedIntervals": 21
        },
        {
          "type": "4,3,2,1,1,1,1,1,1,1,1,1,1,1",
          "index": 21,
          "U": "5718105620541015466",
          "reproducedL64": "24052460233250957143171",
          "candidate": "34818614007285821984255",
          "saving": "1277584996386364580153917797791201506654761642983424000000",
          "improvedIntervals": 31
        },
        {
          "type": "4,3,1,1,1,1,1,1,1,1,1,1,1,1,1",
          "index": 22,
          "U": "308221730165918403444760",
          "reproducedL64": "4759814609439471944440450",
          "candidate": "6010804553728270762804338",
          "saving": "140838100847645761641236137182044625234310789854265344000000",
          "improvedIntervals": 35
        },
        {
          "type": "5,2,1,1,1,1,1,1,1,1,1,1,1,1,1",
          "index": 23,
          "U": "940394497462022265726323",
          "reproducedL64": "10736235511144862520975098",
          "candidate": "13609460737595607418136265",
          "saving": "194082895413323157252739360329688266591555334557759897600000",
          "improvedIntervals": 35
        },
        {
          "type": "4,2,2,2,2,1,1,1,1,1,1,1,1",
          "index": 24,
          "U": "1",
          "reproducedL64": "302734402860683",
          "candidate": "520573702923599",
          "saving": "10663245549923707383338966759194167808483737600000",
          "improvedIntervals": 21
        },
        {
          "type": "5,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1",
          "index": 25,
          "U": "65930835313005387542839528",
          "reproducedL64": "172632483446034526361590912",
          "candidate": "198968870610528312228375478",
          "saving": "1236822424813952911168514586734146545165744746500091412480000",
          "improvedIntervals": 38
        },
        {
          "type": "4,3,2,2,1,1,1,1,1,1,1,1,1",
          "index": 26,
          "U": "1066932",
          "reproducedL64": "3220776950569280555",
          "candidate": "5258698466492539536",
          "saving": "88672327738786019121561570188999733078888448819200000",
          "improvedIntervals": 26
        },
        {
          "type": "2,2,2,2,2,2,2,1,1,1,1,1,1",
          "index": 27,
          "U": "1",
          "reproducedL64": "31983",
          "candidate": "58396",
          "saving": "1034334225748208584703179875684925440000",
          "improvedIntervals": 6
        },
        {
          "type": "5,2,2,1,1,1,1,1,1,1,1,1,1,1",
          "index": 28,
          "U": "19421357905728400409",
          "reproducedL64": "48956949642446164740118",
          "candidate": "70933778738740942248834",
          "saving": "782375982478213595248468339742236432075810848836812800000",
          "improvedIntervals": 32
        },
        {
          "type": "3,3,3,1,1,1,1,1,1,1,1,1,1,1",
          "index": 29,
          "U": "381084198072537783",
          "reproducedL64": "5750210465571487819211",
          "candidate": "8219351232429894010150",
          "saving": "65112228644471126817185469439211671596316104179712000000",
          "improvedIntervals": 31
        },
        {
          "type": "3,3,3,2,1,1,1,1,1,1,1,1,1",
          "index": 30,
          "U": "55621",
          "reproducedL64": "1083212085970272086",
          "candidate": "1757235123145634638",
          "saving": "13034454999352351035881769970329681197998040678400000",
          "improvedIntervals": 26
        },
        {
          "type": "3,3,2,2,2,2,1,1,1,1,1,1",
          "index": 31,
          "U": "1",
          "reproducedL64": "104643264",
          "candidate": "183262545",
          "saving": "945225490362120529716130616303587123200000",
          "improvedIntervals": 12
        },
        {
          "type": "5,2,2,2,1,1,1,1,1,1,1,1,1",
          "index": 32,
          "U": "4429121",
          "reproducedL64": "5682070461519562869",
          "candidate": "9262259663323384782",
          "saving": "31155636543283425552839025077439351191831735992320000",
          "improvedIntervals": 26
        },
        {
          "type": "3,2,2,2,2,2,2,1,1,1,1,1",
          "index": 33,
          "U": "1",
          "reproducedL64": "3",
          "candidate": "8",
          "saving": "36068461006230285788907072921600000",
          "improvedIntervals": 2
        },
        {
          "type": "4,3,2,2,2,1,1,1,1,1,1,1",
          "index": 34,
          "U": "1",
          "reproducedL64": "12653475018922",
          "candidate": "21759656508297",
          "saving": "62561133707652993333230801171559470592000000000",
          "improvedIntervals": 20
        },
        {
          "type": "3,3,3,2,2,1,1,1,1,1,1,1",
          "index": 35,
          "U": "1",
          "reproducedL64": "5982904794253",
          "candidate": "10285107335924",
          "saving": "19704612649544798690460028000068121868697600000",
          "improvedIntervals": 20
        },
        {
          "type": "5,3,1,1,1,1,1,1,1,1,1,1,1,1",
          "index": 36,
          "U": "120177169025980242290626",
          "reproducedL64": "3160467543286925843026718",
          "candidate": "4041402017983914022005071",
          "saving": "3484589115401981479379448484364908724719773303425433600000",
          "improvedIntervals": 35
        },
        {
          "type": "4,2,2,2,2,2,1,1,1,1,1,1",
          "index": 37,
          "U": "1",
          "reproducedL64": "132896934",
          "candidate": "231583129",
          "saving": "355945917621073819826981223522023731200000",
          "improvedIntervals": 12
        },
        {
          "type": "5,3,2,1,1,1,1,1,1,1,1,1,1",
          "index": 38,
          "U": "173892009352863775",
          "reproducedL64": "8300591806244662196243",
          "candidate": "12226292872466879837905",
          "saving": "13664944359384896834120175370478552834455765496758272000",
          "improvedIntervals": 31
        },
        {
          "type": "4,3,3,1,1,1,1,1,1,1,1,1,1",
          "index": 39,
          "U": "8188886824009719",
          "reproducedL64": "1989218194346483146370",
          "candidate": "2893156046945509559371",
          "saving": "2622092260664325737462805039304605196441664849018880000",
          "improvedIntervals": 31
        }
      ],
      "states": 1809446,
      "pairedTerms": 1715774
    }
  ]
}
```
