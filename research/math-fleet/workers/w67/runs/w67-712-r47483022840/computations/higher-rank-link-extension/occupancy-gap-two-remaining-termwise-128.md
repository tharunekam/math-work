# Remaining widened roster: 128-bin termwise refinement

Disjoint W67 repeated-fibre lower construction, root IN_PROGRESS. This run independently executed the literal 64-bin replay from occupancy-gap-two-remaining-termwise-64.md (blob 78fe99e66967665682a0151ff025d94617a0dbc5) using its three pinned inputs and obtained a byte-identical JSON serialization of the entire prior receipt. Then refine exactly that 56-type roster to 128 priority intervals with the same order-two rational log-mean, scale 10^30, probabilities, and q. Take the maximum of old and new lower certificates per type. Credit only W[max(0,new-U)-max(0,old-U)] beyond the already credited value, using the preceding 64-bin whole numerator, so no double counting. Older whole missing-weight numerator and independent-parent U still pinned. The gain is mesh refinement, not the new second-moment theorem; no full density proof or Lean claim.

Input Git blobs (in CLI order): 03861eff2baa73e4eb662049bc66e309ff0bbfe5, 5c291571dad7564ffe058880ae42c9167b064d98, af52c4573accd5500e871d85b9b5ecbd1a6096ae, 78fe99e66967665682a0151ff025d94617a0dbc5. Replay with Node.js. Baseline reproduction is the unmodified replay from the fourth input.

```js
function replay(input,widened,latest,previous){
const S=10n**30n,P=10n**9n,D=128,fac=[1n];for(let i=1;i<=100;i++)fac.push(fac[i-1]*BigInt(i));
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
let old=previous.results.find(x=>x.r===r&&x.g===g).details.find(x=>x.type===a0.type); if(!old||old.U!==String(U)||old.reproducedL64!==a0.L64)throw Error("previous pin mismatch"); const oldCandidate=BigInt(old.candidate); if(candidate<oldCandidate)candidate=oldCandidate;
let oldCredit=oldCandidate>U?oldCandidate-U:0n,newCredit=candidate>U?candidate-U:0n;
let delta=newCredit>oldCredit?a.W*(newCredit-oldCredit):0n;saving+=delta;details.push({type:a.t,index:a0.index,U:String(U),reproducedL64:old.reproducedL64,previousCandidate:old.candidate,newLeft128:String(baseline),candidate:String(candidate),saving:String(delta),improvedIntervals:improved})}
let prior=previous.results.find(x=>x.r===r&&x.g===g);let upper=BigInt(prior.upperNumerator)-saving;if(BigInt(prev.upperDenominator)!==den*S||upper<0n)throw Error("denominator");results.push({r,g,q,previous:prior.lower,lower:Number((den*S-upper)*P/(den*S)),upperNumerator:String(upper),upperDenominator:String(den*S),saving:String(saving),details,states:states-start,pairedTerms:pairs-startPairs})}
return {scale:String(S),priorityBins:D,results};}

const fs=require("node:fs");
const docs=process.argv.slice(2).map(p=>fs.readFileSync(p,"utf8"));
const receipt=s=>JSON.parse(s.split("\x60\x60\x60json\n")[1].split("\n\x60\x60\x60")[0]);
const input=JSON.parse(docs[0].split("\n").find(x=>x.startsWith("const input=")).slice(12,-1));
console.log(JSON.stringify(replay(input,receipt(docs[1]),receipt(docs[2]),receipt(docs[3])),null,2));
```

## Executed receipt
```json
{
  "scale": "1000000000000000000000000000000",
  "priorityBins": 128,
  "results": [
    {
      "r": 14,
      "g": 2,
      "q": 48,
      "previous": 919098000,
      "lower": 919098000,
      "upperNumerator": "27882812589207562228667904997113650146937175850297248",
      "upperDenominator": "344649238497994142121984000000000000000000000000000000",
      "saving": "17803763386735749910271069449476814451389440",
      "details": [
        {
          "type": "2,2,2,2,2,1,1,1,1",
          "index": 12,
          "U": "1",
          "reproducedL64": "310568180333519168",
          "previousCandidate": "405472849790481466",
          "newLeft128": "356118146207273966",
          "candidate": "405781872804643208",
          "saving": "177901832462185834797128290564608000",
          "improvedIntervals": 89
        },
        {
          "type": "3,3,2,1,1,1,1,1,1",
          "index": 13,
          "U": "771622406735448",
          "reproducedL64": "69983846247153101673681",
          "previousCandidate": "87290618528585732164417",
          "newLeft128": "78380340680818776215060",
          "candidate": "87367730335035201536663",
          "saving": "39460079147373377614104861461714178048000",
          "improvedIntervals": 102
        },
        {
          "type": "4,2,2,1,1,1,1,1,1",
          "index": 14,
          "U": "6646118383043164",
          "reproducedL64": "139519937622996634045012",
          "previousCandidate": "174173865925003513528450",
          "newLeft128": "156333903991195786052175",
          "candidate": "174332957628828159168159",
          "saving": "61058463486308975453266187444268255744000",
          "improvedIntervals": 102
        },
        {
          "type": "3,2,2,2,2,1,1,1",
          "index": 15,
          "U": "1",
          "reproducedL64": "8147026323916806",
          "previousCandidate": "10800152402392407",
          "newLeft128": "9416368310234094",
          "candidate": "10808297112299402",
          "saving": "781472981474527354871487108480000",
          "improvedIntervals": 83
        },
        {
          "type": "3,3,2,2,1,1,1,1",
          "index": 16,
          "U": "1",
          "reproducedL64": "30466096293975480894",
          "previousCandidate": "39576166904614128003",
          "newLeft128": "34843896840565224961",
          "candidate": "39607141405207094433",
          "saving": "2971957946259221054121307343742720000",
          "improvedIntervals": 94
        },
        {
          "type": "4,3,1,1,1,1,1,1,1",
          "index": 17,
          "U": "4770928911441360002615",
          "reproducedL64": "5239660302643850115038421",
          "previousCandidate": "6202094807834593811078461",
          "newLeft128": "5712514893098174877793982",
          "candidate": "6207894465135171979913405",
          "saving": "423976091425530685498243335651186180096000",
          "improvedIntervals": 106
        },
        {
          "type": "4,2,2,2,1,1,1,1",
          "index": 18,
          "U": "1",
          "reproducedL64": "47625608079655529204",
          "previousCandidate": "61621730082885141658",
          "newLeft128": "54357494529673824885",
          "candidate": "61670428786374902165",
          "saving": "2336284621837942409373933899369664000",
          "improvedIntervals": 94
        },
        {
          "type": "5,1,1,1,1,1,1,1,1,1",
          "index": 19,
          "U": "60427445384455869541108139",
          "reproducedL64": "315048185640682087165408901",
          "previousCandidate": "352256006462420401899236615",
          "newLeft128": "333608224827674497114389316",
          "candidate": "352590731821949859160768517",
          "saving": "15905268618734108632036721930946718859059200",
          "improvedIntervals": 109
        },
        {
          "type": "5,2,1,1,1,1,1,1,1",
          "index": 20,
          "U": "50115425121100072963058",
          "reproducedL64": "14149590170160664826973938",
          "previousCandidate": "16851712696893292146463195",
          "newLeft128": "15475745649602441942834477",
          "candidate": "16868048119710632798407142",
          "saving": "716507375412242020420897754484162417868800",
          "improvedIntervals": 106
        },
        {
          "type": "4,3,2,1,1,1,1,1",
          "index": 21,
          "U": "39354371379",
          "reproducedL64": "22482300174376477507519",
          "previousCandidate": "28255011183122999642795",
          "newLeft128": "25277189035717868419289",
          "candidate": "28278612855029124342674",
          "saving": "905818334741295681190172487620467046400",
          "improvedIntervals": 101
        },
        {
          "type": "2,2,2,2,2,2,1,1",
          "index": 22,
          "U": "1",
          "reproducedL64": "931242450",
          "previousCandidate": "1255689924",
          "newLeft128": "1085828060",
          "candidate": "1256530305",
          "saving": "12094998836247955141113600",
          "improvedIntervals": 59
        },
        {
          "type": "5,2,2,1,1,1,1,1",
          "index": 23,
          "U": "617767185543",
          "reproducedL64": "45750754011306254507012",
          "previousCandidate": "57484378818215083837432",
          "newLeft128": "51433316274068255248347",
          "candidate": "57533947909359190517564",
          "saving": "570729799652147409754265456546154639360",
          "improvedIntervals": 101
        },
        {
          "type": "3,3,3,1,1,1,1,1",
          "index": 24,
          "U": "26337843",
          "reproducedL64": "5421156479435868583200",
          "previousCandidate": "6731990055911745851782",
          "newLeft128": "6057290076224937189108",
          "candidate": "6737406493401605883143",
          "saving": "46195488059867642669376360548443852800",
          "improvedIntervals": 101
        },
        {
          "type": "3,3,2,2,2,1,1",
          "index": 25,
          "U": "1",
          "reproducedL64": "727213748389",
          "previousCandidate": "981154340198",
          "newLeft128": "848214652158",
          "candidate": "981836065401",
          "saving": "3190757771927702198686464000",
          "improvedIntervals": 69
        },
        {
          "type": "4,3,2,2,1,1,1",
          "index": 26,
          "U": "1",
          "reproducedL64": "1541840001523000057",
          "previousCandidate": "2024866428284979856",
          "newLeft128": "1773384824066127725",
          "candidate": "2026387918438786897",
          "saving": "7121207360102969621664712343808000",
          "improvedIntervals": 90
        },
        {
          "type": "5,3,1,1,1,1,1,1",
          "index": 27,
          "U": "205249529641811642083",
          "reproducedL64": "3192777313584075693154768",
          "previousCandidate": "3808176785336852024825451",
          "newLeft128": "3494473394071225256706572",
          "candidate": "3811620729191726252093674",
          "saving": "8811769776233943693016339413226459269120",
          "improvedIntervals": 105
        },
        {
          "type": "3,3,3,2,1,1,1",
          "index": 28,
          "U": "1",
          "reproducedL64": "752909661645854579",
          "previousCandidate": "986902799701978112",
          "newLeft128": "865104475418479196",
          "candidate": "987625320341185336",
          "saving": "1502976621198055267130263068672000",
          "improvedIntervals": 90
        },
        {
          "type": "6,1,1,1,1,1,1,1,1",
          "index": 29,
          "U": "45195051122111308235327594",
          "reproducedL64": "320931281075280865121950455",
          "previousCandidate": "360705415501130723935325621",
          "newLeft128": "340742269712840887279108637",
          "candidate": "361049148267834441346279607",
          "saving": "628202958248057208524226280013634608025600",
          "improvedIntervals": 109
        },
        {
          "type": "4,2,2,2,2,1,1",
          "index": 30,
          "U": "1",
          "reproducedL64": "912525203842",
          "previousCandidate": "1229024511661",
          "newLeft128": "1063385495222",
          "candidate": "1229873540676",
          "saving": "1490178474560906571561120000",
          "improvedIntervals": 70
        },
        {
          "type": "4,4,1,1,1,1,1,1",
          "index": 31,
          "U": "238329359605430696287",
          "reproducedL64": "3370399615572506446865285",
          "previousCandidate": "4021169924607407224939391",
          "newLeft128": "3689420218492877040443669",
          "candidate": "4024812108697785434647428",
          "saving": "5824370445538030896907057987730544940800",
          "improvedIntervals": 106
        },
        {
          "type": "3,2,2,2,2,2,1",
          "index": 32,
          "U": "1",
          "reproducedL64": "0",
          "previousCandidate": "0",
          "newLeft128": "0",
          "candidate": "0",
          "saving": "0",
          "improvedIntervals": 0
        },
        {
          "type": "6,2,1,1,1,1,1,1",
          "index": 33,
          "U": "3921521724901460044687",
          "reproducedL64": "9111738612737216767381763",
          "previousCandidate": "10940079724045499935083325",
          "newLeft128": "10007008011421669421683793",
          "candidate": "10950329591414646040293128",
          "saving": "13112796738253829805122848622162306012160",
          "improvedIntervals": 106
        },
        {
          "type": "5,2,2,2,1,1,1",
          "index": 34,
          "U": "1",
          "reproducedL64": "2844357890921760919",
          "previousCandidate": "3723341218800716066",
          "newLeft128": "3266043194615357583",
          "candidate": "3726187424024457633",
          "saving": "2664285080906603784441605252659200",
          "improvedIntervals": 90
        },
        {
          "type": "5,3,2,1,1,1,1",
          "index": 35,
          "U": "3443",
          "reproducedL64": "5733386327881448144367",
          "previousCandidate": "7266777942273679607131",
          "newLeft128": "6474200176520699440902",
          "candidate": "7272550477026390091979",
          "saving": "5403573183118399694551792698096844800",
          "improvedIntervals": 99
        },
        {
          "type": "4,3,3,1,1,1,1",
          "index": 36,
          "U": "1",
          "reproducedL64": "1579429754583140374284",
          "previousCandidate": "1981434722598396674110",
          "newLeft128": "1774034830449783280475",
          "candidate": "1982961005326930650628",
          "saving": "1190606434185379739539561186500864000",
          "improvedIntervals": 99
        },
        {
          "type": "4,4,2,1,1,1,1",
          "index": 37,
          "U": "1847",
          "reproducedL64": "5155982431200258031742",
          "previousCandidate": "6529764776349277919887",
          "newLeft128": "5819787605142550347533",
          "candidate": "6534938997650598652526",
          "saving": "3027188733490134130523733969345504000",
          "improvedIntervals": 99
        },
        {
          "type": "6,2,2,1,1,1,1",
          "index": 38,
          "U": "157610",
          "reproducedL64": "12349809993959736729864",
          "previousCandidate": "15641669702488720708983",
          "newLeft128": "13940774805734135128367",
          "candidate": "15654489574658194532497",
          "saving": "3000116951805598344357990722571801600",
          "improvedIntervals": 99
        },
        {
          "type": "4,3,2,2,2,1",
          "index": 39,
          "U": "1",
          "reproducedL64": "167680847",
          "previousCandidate": "238418004",
          "newLeft128": "201037654",
          "candidate": "238600530",
          "saving": "20340420734392222464000",
          "improvedIntervals": 50
        }
      ],
      "states": 1148451,
      "pairedTerms": 1131021
    },
    {
      "r": 20,
      "g": 2,
      "q": 88,
      "previous": 953146835,
      "lower": 953146836,
      "upperNumerator": "36340622642161900509896725559271140715223963755322816091964954546400",
      "upperDenominator": "775627936381895764407110123826159026176000000000000000000000000000000",
      "saving": "433271303062564766028764276507928047268015379107467538432000",
      "details": [
        {
          "type": "3,3,2,1,1,1,1,1,1,1,1,1,1,1,1",
          "index": 12,
          "U": "80917276639521560466",
          "reproducedL64": "60214371423538692147671",
          "previousCandidate": "85554492519330876839235",
          "newLeft128": "72308651743381298175176",
          "candidate": "85773060592187986717115",
          "saving": "319886871640788348407837232980639965347629671710720000000",
          "improvedIntervals": 64
        },
        {
          "type": "3,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1",
          "index": 13,
          "U": "619696577729850587406731",
          "reproducedL64": "6470215973259961826567284",
          "previousCandidate": "8071562989478663268251885",
          "newLeft128": "7256779155883751399006807",
          "candidate": "8088994616603610402263420",
          "saving": "20465817116894013658886467824847150839625993795461120000000",
          "improvedIntervals": 72
        },
        {
          "type": "4,2,2,1,1,1,1,1,1,1,1,1,1,1,1",
          "index": 14,
          "U": "241682436153512974260",
          "reproducedL64": "120061375772748969110228",
          "previousCandidate": "170795440734134883641678",
          "newLeft128": "144276077280308029408095",
          "candidate": "171240031590127518138991",
          "saving": "488013103507667007234931313140587148321621780629504000000",
          "improvedIntervals": 65
        },
        {
          "type": "4,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1",
          "index": 15,
          "U": "73686848615837436459378618",
          "reproducedL64": "178717026556110436967733623",
          "previousCandidate": "205063329595469263868411171",
          "newLeft128": "191913295355531738002290817",
          "candidate": "205433616143828590341228763",
          "saving": "391265545822177552437394634754113468964422029310106009600000",
          "improvedIntervals": 78
        },
        {
          "type": "2,2,2,2,2,2,1,1,1,1,1,1,1,1",
          "index": 16,
          "U": "1",
          "reproducedL64": "168153074631",
          "previousCandidate": "296128902498",
          "newLeft128": "226256728008",
          "candidate": "296997251165",
          "saving": "637585715008424356967896610366271379968000000",
          "improvedIntervals": 33
        },
        {
          "type": "3,3,2,2,1,1,1,1,1,1,1,1,1,1",
          "index": 17,
          "U": "10400534233",
          "reproducedL64": "19877106204192425248",
          "previousCandidate": "32106048106100298863",
          "newLeft128": "25547316620104217340",
          "candidate": "32198624810995268965",
          "saving": "60421796324953174696986631948359187260714295296000000",
          "improvedIntervals": 55
        },
        {
          "type": "4,2,2,2,1,1,1,1,1,1,1,1,1,1",
          "index": 18,
          "U": "33779710864",
          "reproducedL64": "34010838849626314615",
          "previousCandidate": "54861673024341334316",
          "newLeft128": "43683260652762774403",
          "candidate": "55021491554384329420",
          "saving": "52154171409355921246938502495789180474950352896000000",
          "improvedIntervals": 56
        },
        {
          "type": "3,2,2,2,2,2,1,1,1,1,1,1,1",
          "index": 19,
          "U": "1",
          "reproducedL64": "5458755657",
          "previousCandidate": "9580698994",
          "newLeft128": "7330312428",
          "candidate": "9606703417",
          "saving": "4073337330819506686685014035876002856960000",
          "improvedIntervals": 29
        },
        {
          "type": "3,3,2,2,2,1,1,1,1,1,1,1,1",
          "index": 20,
          "U": "1",
          "reproducedL64": "207710633445849",
          "previousCandidate": "358473849379961",
          "newLeft128": "276487390979928",
          "candidate": "359506126787570",
          "saving": "134746760200989782328550008810163395106406400000",
          "improvedIntervals": 43
        },
        {
          "type": "4,3,2,1,1,1,1,1,1,1,1,1,1,1",
          "index": 21,
          "U": "5718105620541015466",
          "reproducedL64": "24052460233250957143171",
          "previousCandidate": "34818614007285821984255",
          "newLeft128": "29167966420026551435258",
          "candidate": "34907437171359163455765",
          "saving": "10540360479092107763145625692583362112073308815360000000",
          "improvedIntervals": 63
        },
        {
          "type": "4,3,1,1,1,1,1,1,1,1,1,1,1,1,1",
          "index": 22,
          "U": "308221730165918403444760",
          "reproducedL64": "4759814609439471944440450",
          "previousCandidate": "6010804553728270762804338",
          "newLeft128": "5372537887778745900492013",
          "candidate": "6023962340449194897700640",
          "saving": "1481321014284287317154208675254348189160026503397376000000",
          "improvedIntervals": 71
        },
        {
          "type": "5,2,1,1,1,1,1,1,1,1,1,1,1,1,1",
          "index": 23,
          "U": "940394497462022265726323",
          "reproducedL64": "10736235511144862520975098",
          "previousCandidate": "13609460737595607418136265",
          "newLeft128": "12142635367517253429233879",
          "candidate": "13639759270459413896799089",
          "saving": "2046629317760549148356244908098706015467291381609267200000",
          "improvedIntervals": 71
        },
        {
          "type": "4,2,2,2,2,1,1,1,1,1,1,1,1",
          "index": 24,
          "U": "1",
          "reproducedL64": "302734402860683",
          "previousCandidate": "520573702923599",
          "newLeft128": "402192054942715",
          "candidate": "522064674684037",
          "saving": "72983148518015856834689572225160303368396800000",
          "improvedIntervals": 43
        },
        {
          "type": "5,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1",
          "index": 25,
          "U": "65930835313005387542839528",
          "reproducedL64": "172632483446034526361590912",
          "previousCandidate": "198968870610528312228375478",
          "newLeft128": "185810267567444530218120169",
          "candidate": "199334074666216950080556482",
          "saving": "17150893282647144987319060319082751158294041860991877120000",
          "improvedIntervals": 77
        },
        {
          "type": "4,3,2,2,1,1,1,1,1,1,1,1,1",
          "index": 26,
          "U": "1066932",
          "reproducedL64": "3220776950569280555",
          "previousCandidate": "5258698466492539536",
          "newLeft128": "4162769472291698685",
          "candidate": "5273370350867915115",
          "saving": "638390698421708940981071411085885131509562572800000",
          "improvedIntervals": 53
        },
        {
          "type": "2,2,2,2,2,2,2,1,1,1,1,1,1",
          "index": 27,
          "U": "1",
          "reproducedL64": "31983",
          "previousCandidate": "58396",
          "newLeft128": "44578",
          "candidate": "59510",
          "saving": "43624288323306870229028977454776320000",
          "improvedIntervals": 12
        },
        {
          "type": "5,2,2,1,1,1,1,1,1,1,1,1,1,1",
          "index": 28,
          "U": "19421357905728400409",
          "reproducedL64": "48956949642446164740118",
          "previousCandidate": "70933778738740942248834",
          "newLeft128": "59400233404032037840115",
          "candidate": "71118375974100918265149",
          "saving": "6571668858355583340936464734246424996200038961152000000",
          "improvedIntervals": 64
        },
        {
          "type": "3,3,3,1,1,1,1,1,1,1,1,1,1,1",
          "index": 29,
          "U": "381084198072537783",
          "reproducedL64": "5750210465571487819211",
          "previousCandidate": "8219351232429894010150",
          "newLeft128": "6926269614322052652451",
          "candidate": "8239584720799033430269",
          "saving": "533565173217280025791231244712854863118204977152000000",
          "improvedIntervals": 63
        },
        {
          "type": "3,3,3,2,1,1,1,1,1,1,1,1,1",
          "index": 30,
          "U": "55621",
          "reproducedL64": "1083212085970272086",
          "previousCandidate": "1757235123145634638",
          "newLeft128": "1395099556351988072",
          "candidate": "1761958027138106775",
          "saving": "91332901341357645526878138038506166422251110400000",
          "improvedIntervals": 53
        },
        {
          "type": "3,3,2,2,2,2,1,1,1,1,1,1",
          "index": 31,
          "U": "1",
          "reproducedL64": "104643264",
          "previousCandidate": "183262545",
          "newLeft128": "140331118",
          "candidate": "183720387",
          "saving": "5504552108004828835388264026857062400000",
          "improvedIntervals": 24
        },
        {
          "type": "5,2,2,2,1,1,1,1,1,1,1,1,1",
          "index": 32,
          "U": "4429121",
          "reproducedL64": "5682070461519562869",
          "previousCandidate": "9262259663323384782",
          "newLeft128": "7337807794718040845",
          "candidate": "9288359998300306886",
          "saving": "227131166640363221978833574515476237657994690560000",
          "improvedIntervals": 53
        },
        {
          "type": "3,2,2,2,2,2,2,1,1,1,1,1",
          "index": 33,
          "U": "1",
          "reproducedL64": "3",
          "previousCandidate": "8",
          "newLeft128": "18",
          "candidate": "22",
          "saving": "100991690817444800208939804180480000",
          "improvedIntervals": 4
        },
        {
          "type": "4,3,2,2,2,1,1,1,1,1,1,1",
          "index": 34,
          "U": "1",
          "reproducedL64": "12653475018922",
          "previousCandidate": "21759656508297",
          "newLeft128": "16807406456855",
          "candidate": "21817263797670",
          "saving": "395772622938033300822487493943052141363200000",
          "improvedIntervals": 40
        },
        {
          "type": "3,3,3,2,2,1,1,1,1,1,1,1",
          "index": 35,
          "U": "1",
          "reproducedL64": "5982904794253",
          "previousCandidate": "10285107335924",
          "newLeft128": "7945271728617",
          "candidate": "10311945592033",
          "saving": "122922488119706445033009667843992340070400000",
          "improvedIntervals": 40
        },
        {
          "type": "5,3,1,1,1,1,1,1,1,1,1,1,1,1",
          "index": 36,
          "U": "120177169025980242290626",
          "reproducedL64": "3160467543286925843026718",
          "previousCandidate": "4041402017983914022005071",
          "newLeft128": "3590661315498478499355505",
          "candidate": "4050328598191181775237733",
          "saving": "35309623043992244599923125444654060601625493407334400000",
          "improvedIntervals": 71
        },
        {
          "type": "4,2,2,2,2,2,1,1,1,1,1,1",
          "index": 37,
          "U": "1",
          "reproducedL64": "132896934",
          "previousCandidate": "231583129",
          "newLeft128": "177741128",
          "candidate": "232152969",
          "saving": "2055325181979026605395080643364454400000",
          "improvedIntervals": 24
        },
        {
          "type": "5,3,2,1,1,1,1,1,1,1,1,1,1",
          "index": 38,
          "U": "173892009352863775",
          "reproducedL64": "8300591806244662196243",
          "previousCandidate": "12226292872466879837905",
          "newLeft128": "10157868109178770579340",
          "candidate": "12257141562899504652027",
          "saving": "107380982711291684950386092137931031713156521132032000",
          "improvedIntervals": 62
        },
        {
          "type": "4,3,3,1,1,1,1,1,1,1,1,1,1",
          "index": 39,
          "U": "8188886824009719",
          "reproducedL64": "1989218194346483146370",
          "previousCandidate": "2893156046945509559371",
          "newLeft128": "2417915570284883722573",
          "candidate": "2900189444007639258413",
          "saving": "20402084003633584387042513763149902647868603432960000",
          "improvedIntervals": 62
        }
      ],
      "states": 3572172,
      "pairedTerms": 3478499
    }
  ]
}
```
