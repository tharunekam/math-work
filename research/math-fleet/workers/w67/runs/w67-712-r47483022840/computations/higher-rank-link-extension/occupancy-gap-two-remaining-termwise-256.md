# Remaining widened roster: 256-bin termwise refinement

Disjoint W67 repeated-fibre lower construction. Root IN_PROGRESS. The exact entire preceding 128-bin JSON receipt was reproduced using its original inputs and literal replay; then the identical 56-type roster was refined to 256 bins. Retain the same q,p, scale 10^30, and order-two rational logarithmic mean. Only incremental positive savings over previous credit are deducted from the missing numerator. Older U and original whole baseline remain pinned. Numerical gains are mesh refinement, not the third-moment theorem. No full density proof or native Lean verdict for this calculation.

Pinned input files in CLI order (same directory):
- occupancy-full-partition-harris.md (blob 03861eff2baa73e4eb662049bc66e309ff0bbfe5)
- occupancy-gap-two-widened-coverage.md (blob 5c291571dad7564ffe058880ae42c9167b064d98)
- occupancy-gap-two-termwise-order2-512.md (blob af52c4573accd5500e871d85b9b5ecbd1a6096ae)
- occupancy-gap-two-remaining-termwise-128.md (blob 50fbd74d8ad6be39daae88cb7ecb210f625a182c)

For independent 128-bin baseline reproduction use the previous literal replay with its fourth input occupancy-gap-two-remaining-termwise-64.md (blob 78fe99e66967665682a0151ff025d94617a0dbc5). Both entire prior and new receipts were actually evaluated in BigInt JavaScript, including the preceding full receipt equality assertion.

## Literal replay
```js
function replay(input,widened,latest,previous){
const S=10n**30n,P=10n**9n,D=256,fac=[1n];for(let i=1;i<=100;i++)fac.push(fac[i-1]*BigInt(i));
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
let delta=newCredit>oldCredit?a.W*(newCredit-oldCredit):0n;saving+=delta;details.push({type:a.t,index:a0.index,U:String(U),reproducedL64:old.reproducedL64,previousCandidate:old.candidate,newLeft256:String(baseline),candidate:String(candidate),saving:String(delta),improvedIntervals:improved})}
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
  "priorityBins": 256,
  "results": [
    {
      "r": 14,
      "g": 2,
      "q": 48,
      "previous": 919098000,
      "lower": 919098000,
      "upperNumerator": "27882812584755083060627598495428114733585778359477408",
      "upperDenominator": "344649238497994142121984000000000000000000000000000000",
      "saving": "4452479168040306501685535413351397490819840",
      "details": [
        {
          "type": "2,2,2,2,2,1,1,1,1",
          "index": 12,
          "U": "1",
          "reproducedL64": "310568180333519168",
          "previousCandidate": "405781872804643208",
          "newLeft256": "380471359558125699",
          "candidate": "405857856743138493",
          "saving": "43743285375276607856685265155840000",
          "improvedIntervals": 177
        },
        {
          "type": "3,3,2,1,1,1,1,1,1",
          "index": 13,
          "U": "771622406735448",
          "reproducedL64": "69983846247153101673681",
          "previousCandidate": "87367730335035201536663",
          "newLeft256": "82809567355424695424792",
          "candidate": "87386930626475210379139",
          "saving": "9825279094866776412671321290741260288000",
          "improvedIntervals": 204
        },
        {
          "type": "4,2,2,1,1,1,1,1,1",
          "index": 14,
          "U": "6646118383043164",
          "reproducedL64": "139519937622996634045012",
          "previousCandidate": "174332957628828159168159",
          "newLeft256": "165204688507494410406410",
          "candidate": "174372571480129959804782",
          "saving": "15203563951575241634412173041945824768000",
          "improvedIntervals": 204
        },
        {
          "type": "3,2,2,2,2,1,1,1",
          "index": 15,
          "U": "1",
          "reproducedL64": "8147026323916806",
          "previousCandidate": "10808297112299402",
          "newLeft256": "10097922359294870",
          "candidate": "10810286628468882",
          "saving": "190891161307050726498506449920000",
          "improvedIntervals": 165
        },
        {
          "type": "3,3,2,2,1,1,1,1",
          "index": 16,
          "U": "1",
          "reproducedL64": "30466096293975480894",
          "previousCandidate": "39607141405207094433",
          "newLeft256": "37180940325278411640",
          "candidate": "39614775350103186555",
          "saving": "732465827080932992874533182764288000",
          "improvedIntervals": 187
        },
        {
          "type": "4,3,1,1,1,1,1,1,1",
          "index": 17,
          "U": "4770928911441360002615",
          "reproducedL64": "5239660302643850115038421",
          "previousCandidate": "6207894465135171979913405",
          "newLeft256": "5958111031660646172287085",
          "candidate": "6209344325715975281855176",
          "saving": "105990093949112061303471374111384254464000",
          "improvedIntervals": 212
        },
        {
          "type": "4,2,2,2,1,1,1,1",
          "index": 18,
          "U": "1",
          "reproducedL64": "47625608079655529204",
          "previousCandidate": "61670428786374902165",
          "newLeft256": "57947029085912250113",
          "candidate": "61682448999407039073",
          "saving": "576660913859897699064424861084416000",
          "improvedIntervals": 187
        },
        {
          "type": "5,1,1,1,1,1,1,1,1,1",
          "index": 19,
          "U": "60427445384455869541108139",
          "reproducedL64": "315048185640682087165408901",
          "previousCandidate": "352590731821949859160768517",
          "newLeft256": "343088534040353121621307253",
          "candidate": "352674447097195877990014670",
          "saving": "3977929673900350850703243978321209112268800",
          "improvedIntervals": 219
        },
        {
          "type": "5,2,1,1,1,1,1,1,1",
          "index": 20,
          "U": "50115425121100072963058",
          "reproducedL64": "14149590170160664826973938",
          "previousCandidate": "16868048119710632798407142",
          "newLeft256": "16165660375405157365296592",
          "candidate": "16872131217308137691070991",
          "saving": "179093591629269733842933562210909122969600",
          "improvedIntervals": 212
        },
        {
          "type": "4,3,2,1,1,1,1,1",
          "index": 21,
          "U": "39354371379",
          "reproducedL64": "22482300174376477507519",
          "previousCandidate": "28278612855029124342674",
          "newLeft256": "26754937904628881094357",
          "candidate": "28284481462926840909710",
          "saving": "225233731504408712580776795003307417600",
          "improvedIntervals": 201
        },
        {
          "type": "2,2,2,2,2,2,1,1",
          "index": 22,
          "U": "1",
          "reproducedL64": "931242450",
          "previousCandidate": "1256530305",
          "newLeft256": "1169253346",
          "candidate": "1256732733",
          "saving": "2913400498611940373836800",
          "improvedIntervals": 116
        },
        {
          "type": "5,2,2,1,1,1,1,1",
          "index": 23,
          "U": "617767185543",
          "reproducedL64": "45750754011306254507012",
          "previousCandidate": "57533947909359190517564",
          "newLeft256": "54437376761317922277165",
          "candidate": "57546276115324399336293",
          "saving": "141944795803070998581805992647658961920",
          "improvedIntervals": 201
        },
        {
          "type": "3,3,3,1,1,1,1,1",
          "index": 24,
          "U": "26337843",
          "reproducedL64": "5421156479435868583200",
          "previousCandidate": "6737406493401605883143",
          "newLeft256": "6392510027123273724505",
          "candidate": "6738755538842278520226",
          "saving": "11505682962921468787800579384697958400",
          "improvedIntervals": 201
        },
        {
          "type": "3,3,2,2,2,1,1",
          "index": 25,
          "U": "1",
          "reproducedL64": "727213748389",
          "previousCandidate": "981836065401",
          "newLeft256": "913520234170",
          "candidate": "982000449026",
          "saving": "769383802649876397984000000",
          "improvedIntervals": 137
        },
        {
          "type": "4,3,2,2,1,1,1",
          "index": 26,
          "U": "1",
          "reproducedL64": "1541840001523000057",
          "previousCandidate": "2026387918438786897",
          "newLeft256": "1897377519270547063",
          "candidate": "2026761209571693574",
          "saving": "1747157913881139671294582174976000",
          "improvedIntervals": 180
        },
        {
          "type": "5,3,1,1,1,1,1,1",
          "index": 27,
          "U": "205249529641811642083",
          "reproducedL64": "3192777313584075693154768",
          "previousCandidate": "3811620729191726252093674",
          "newLeft256": "3651543524432050973388524",
          "candidate": "3812481473874208006864305",
          "saving": "2202325095228302318692103555786701424640",
          "improvedIntervals": 211
        },
        {
          "type": "3,3,3,2,1,1,1",
          "index": 28,
          "U": "1",
          "reproducedL64": "752909661645854579",
          "previousCandidate": "987625320341185336",
          "newLeft256": "925156519487983228",
          "candidate": "987802643174536774",
          "saving": "368864304311412999320679512064000",
          "improvedIntervals": 179
        },
        {
          "type": "6,1,1,1,1,1,1,1,1",
          "index": 29,
          "U": "45195051122111308235327594",
          "reproducedL64": "320931281075280865121950455",
          "previousCandidate": "361049148267834441346279607",
          "newLeft256": "350876711678624344815498249",
          "candidate": "361135118943717799183057851",
          "saving": "157119245367323385604164268557651438182400",
          "improvedIntervals": 218
        },
        {
          "type": "4,2,2,2,2,1,1",
          "index": 30,
          "U": "1",
          "reproducedL64": "912525203842",
          "previousCandidate": "1229873540676",
          "newLeft256": "1144766597496",
          "candidate": "1230078487220",
          "saving": "359713181656635985930752000",
          "improvedIntervals": 139
        },
        {
          "type": "4,4,1,1,1,1,1,1",
          "index": 31,
          "U": "238329359605430696287",
          "reproducedL64": "3370399615572506446865285",
          "previousCandidate": "4024812108697785434647428",
          "newLeft256": "3855522230387654258790085",
          "candidate": "4025722392258746650822463",
          "saving": "1455672897898764458158359908448598944000",
          "improvedIntervals": 211
        },
        {
          "type": "3,2,2,2,2,2,1",
          "index": 32,
          "U": "1",
          "reproducedL64": "0",
          "previousCandidate": "0",
          "newLeft256": "0",
          "candidate": "0",
          "saving": "0",
          "improvedIntervals": 0
        },
        {
          "type": "6,2,1,1,1,1,1,1",
          "index": 33,
          "U": "3921521724901460044687",
          "reproducedL64": "9111738612737216767381763",
          "previousCandidate": "10950329591414646040293128",
          "newLeft256": "10473934196769999375340095",
          "candidate": "10952890767925144986491702",
          "saving": "3276548445305466918145910665278990305280",
          "improvedIntervals": 211
        },
        {
          "type": "5,2,2,2,1,1,1",
          "index": 34,
          "U": "1",
          "reproducedL64": "2844357890921760919",
          "previousCandidate": "3726187424024457633",
          "newLeft256": "3491634771307861181",
          "candidate": "3726886927753972494",
          "saving": "654793735546243533435905303193600",
          "improvedIntervals": 180
        },
        {
          "type": "5,3,2,1,1,1,1",
          "index": 35,
          "U": "3443",
          "reproducedL64": "5733386327881448144367",
          "previousCandidate": "7272550477026390091979",
          "newLeft256": "6866874761543230894968",
          "candidate": "7273983257929496516540",
          "saving": "1341202226920284829805190914741913600",
          "improvedIntervals": 198
        },
        {
          "type": "4,3,3,1,1,1,1",
          "index": 36,
          "U": "1",
          "reproducedL64": "1579429754583140374284",
          "previousCandidate": "1982961005326930650628",
          "newLeft256": "1876891979579123728779",
          "candidate": "1983340515958317544446",
          "saving": "296044626020894620521036452331264000",
          "improvedIntervals": 198
        },
        {
          "type": "4,4,2,1,1,1,1",
          "index": 37,
          "U": "1847",
          "reproducedL64": "5155982431200258031742",
          "previousCandidate": "6534938997650598652526",
          "newLeft256": "6171565218213615717940",
          "candidate": "6536223465219164090186",
          "saving": "751480372728212184631647839525760000",
          "improvedIntervals": 198
        },
        {
          "type": "6,2,2,1,1,1,1",
          "index": 38,
          "U": "157610",
          "reproducedL64": "12349809993959736729864",
          "previousCandidate": "15654489574658194532497",
          "newLeft256": "14783827837334411481689",
          "candidate": "15657672796375838616870",
          "saving": "744940145284749859225487087552371200",
          "improvedIntervals": 198
        },
        {
          "type": "4,3,2,2,2,1",
          "index": 39,
          "U": "1",
          "reproducedL64": "167680847",
          "previousCandidate": "238600530",
          "newLeft256": "219309681",
          "candidate": "238642403",
          "saving": "4666263641405638272000",
          "improvedIntervals": 100
        }
      ],
      "states": 2288268,
      "pairedTerms": 2270838
    },
    {
      "r": 20,
      "g": 2,
      "q": 88,
      "previous": 953146836,
      "lower": 953146836,
      "upperNumerator": "36340622533825236098225346286357112130467708506256532875982686130400",
      "upperDenominator": "775627936381895764407110123826159026176000000000000000000000000000000",
      "saving": "108336664411671379272914028584756255249066283215982268416000",
      "details": [
        {
          "type": "3,3,2,1,1,1,1,1,1,1,1,1,1,1,1",
          "index": 12,
          "U": "80917276639521560466",
          "reproducedL64": "60214371423538692147671",
          "previousCandidate": "85773060592187986717115",
          "newLeft256": "78895187732823582891821",
          "candidate": "85826378649170584121646",
          "saving": "78034024947818733876311854743779535786395117297664000000",
          "improvedIntervals": 129
        },
        {
          "type": "3,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1",
          "index": 13,
          "U": "619696577729850587406731",
          "reproducedL64": "6470215973259961826567284",
          "previousCandidate": "8088994616603610402263420",
          "newLeft256": "7669350388625846919970139",
          "candidate": "8093347202346333335227176",
          "saving": "5110207048238361233744717720749103809263492255547392000000",
          "improvedIntervals": 145
        },
        {
          "type": "4,2,2,1,1,1,1,1,1,1,1,1,1,1,1",
          "index": 14,
          "U": "241682436153512974260",
          "reproducedL64": "120061375772748969110228",
          "previousCandidate": "171240031590127518138991",
          "newLeft256": "157466489150172262230792",
          "candidate": "171348475537034945265608",
          "saving": "119035437579469550811708958298752595664758850471936000000",
          "improvedIntervals": 130
        },
        {
          "type": "4,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1",
          "index": 15,
          "U": "73686848615837436459378618",
          "reproducedL64": "178717026556110436967733623",
          "previousCandidate": "205433616143828590341228763",
          "newLeft256": "198679266542921749778335399",
          "candidate": "205526216655589814565853126",
          "saving": "97846897053655289240243553148758019583319256384558694400000",
          "improvedIntervals": 156
        },
        {
          "type": "2,2,2,2,2,2,1,1,1,1,1,1,1,1",
          "index": 16,
          "U": "1",
          "reproducedL64": "168153074631",
          "previousCandidate": "296997251165",
          "newLeft256": "260085962152",
          "candidate": "297144615266",
          "saving": "108202211016532444093769962391815202304000000",
          "improvedIntervals": 66
        },
        {
          "type": "3,3,2,2,1,1,1,1,1,1,1,1,1,1",
          "index": 17,
          "U": "10400534233",
          "reproducedL64": "19877106204192425248",
          "previousCandidate": "32198624810995268965",
          "newLeft256": "28758579013173975862",
          "candidate": "32218678075081622932",
          "saving": "13088111524932979892067405014684745168790818816000000",
          "improvedIntervals": 109
        },
        {
          "type": "4,2,2,2,1,1,1,1,1,1,1,1,1,1",
          "index": 18,
          "U": "33779710864",
          "reproducedL64": "34010838849626314615",
          "previousCandidate": "55021491554384329420",
          "newLeft256": "49158525691071147480",
          "candidate": "55056234518765344400",
          "saving": "11337799935396306824796725111042613541027307520000000",
          "improvedIntervals": 111
        },
        {
          "type": "3,2,2,2,2,2,1,1,1,1,1,1,1",
          "index": 19,
          "U": "1",
          "reproducedL64": "5458755657",
          "previousCandidate": "9606703417",
          "newLeft256": "8418894301",
          "candidate": "9610985757",
          "saving": "670786480640682020310879537930652876800000",
          "improvedIntervals": 58
        },
        {
          "type": "3,3,2,2,2,1,1,1,1,1,1,1,1",
          "index": 20,
          "U": "1",
          "reproducedL64": "207710633445849",
          "previousCandidate": "359506126787570",
          "newLeft256": "316274803628459",
          "candidate": "359694813784240",
          "saving": "24629969914993786075083521263742922104832000000",
          "improvedIntervals": 85
        },
        {
          "type": "4,3,2,1,1,1,1,1,1,1,1,1,1,1",
          "index": 21,
          "U": "5718105620541015466",
          "reproducedL64": "24052460233250957143171",
          "previousCandidate": "34907437171359163455765",
          "newLeft256": "31969873204448607236271",
          "candidate": "34928906123091949674346",
          "saving": "2547651761031022886768119522727075062833799766016000000",
          "improvedIntervals": 127
        },
        {
          "type": "4,3,1,1,1,1,1,1,1,1,1,1,1,1,1",
          "index": 22,
          "U": "308221730165918403444760",
          "reproducedL64": "4759814609439471944440450",
          "previousCandidate": "6023962340449194897700640",
          "newLeft256": "5695047194740127410603998",
          "candidate": "6027245776258102905220866",
          "saving": "369653541735425648568651192000735226873887005196288000000",
          "improvedIntervals": 143
        },
        {
          "type": "5,2,1,1,1,1,1,1,1,1,1,1,1,1,1",
          "index": 23,
          "U": "940394497462022265726323",
          "reproducedL64": "10736235511144862520975098",
          "previousCandidate": "13639759270459413896799089",
          "newLeft256": "12883619177951046077043854",
          "candidate": "13647318478689939078567267",
          "saving": "510615390296031453036140306077991520290687124809318400000",
          "improvedIntervals": 143
        },
        {
          "type": "4,2,2,2,2,1,1,1,1,1,1,1,1",
          "index": 24,
          "U": "1",
          "reproducedL64": "302734402860683",
          "previousCandidate": "522064674684037",
          "newLeft256": "459663299196814",
          "candidate": "522340091249355",
          "saving": "13481655806157216479119736298124048169164800000",
          "improvedIntervals": 86
        },
        {
          "type": "5,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1",
          "index": 25,
          "U": "65930835313005387542839528",
          "reproducedL64": "172632483446034526361590912",
          "previousCandidate": "199334074666216950080556482",
          "newLeft256": "192574599898070510030596278",
          "candidate": "199425404927107317294777957",
          "saving": "4289096831231449179211107715180781953562361871884288000000",
          "improvedIntervals": 155
        },
        {
          "type": "4,3,2,2,1,1,1,1,1,1,1,1,1",
          "index": 26,
          "U": "1066932",
          "reproducedL64": "3220776950569280555",
          "previousCandidate": "5273370350867915115",
          "newLeft256": "4698214533722492227",
          "candidate": "5276466456596055798",
          "saving": "134715149574956226383440125074951435214473625600000",
          "improvedIntervals": 107
        },
        {
          "type": "2,2,2,2,2,2,2,1,1,1,1,1,1",
          "index": 27,
          "U": "1",
          "reproducedL64": "31983",
          "previousCandidate": "59510",
          "newLeft256": "52116",
          "candidate": "59943",
          "saving": "16956298782757517782019342224343040000",
          "improvedIntervals": 22
        },
        {
          "type": "5,2,2,1,1,1,1,1,1,1,1,1,1,1",
          "index": 28,
          "U": "19421357905728400409",
          "reproducedL64": "48956949642446164740118",
          "previousCandidate": "71118375974100918265149",
          "newLeft256": "65121101529308368957768",
          "candidate": "71162998775935760809067",
          "saving": "1588573505008126303741304779147397630288927524454400000",
          "improvedIntervals": 128
        },
        {
          "type": "3,3,3,1,1,1,1,1,1,1,1,1,1,1",
          "index": 29,
          "U": "381084198072537783",
          "reproducedL64": "5750210465571487819211",
          "previousCandidate": "8239584720799033430269",
          "newLeft256": "7568114614777406718867",
          "candidate": "8244502264795624204619",
          "saving": "129677600148597112440217131883069836138757324800000000",
          "improvedIntervals": 127
        },
        {
          "type": "3,3,3,2,1,1,1,1,1,1,1,1,1",
          "index": 30,
          "U": "55621",
          "reproducedL64": "1083212085970272086",
          "previousCandidate": "1761958027138106775",
          "newLeft256": "1572055402917229616",
          "candidate": "1762961881508172158",
          "saving": "19412829964024142285114884841985631951346073600000",
          "improvedIntervals": 107
        },
        {
          "type": "3,3,2,2,2,2,1,1,1,1,1,1",
          "index": 31,
          "U": "1",
          "reproducedL64": "104643264",
          "previousCandidate": "183720387",
          "newLeft256": "161082794",
          "candidate": "183798657",
          "saving": "941026147652548156232585532524544000000",
          "improvedIntervals": 47
        },
        {
          "type": "5,2,2,2,1,1,1,1,1,1,1,1,1",
          "index": 32,
          "U": "4429121",
          "reproducedL64": "5682070461519562869",
          "previousCandidate": "9288359998300306886",
          "newLeft256": "8278432229157255937",
          "candidate": "9293893686775388901",
          "saving": "48155440161248383738586530210326025787525529600000",
          "improvedIntervals": 107
        },
        {
          "type": "3,2,2,2,2,2,2,1,1,1,1,1",
          "index": 33,
          "U": "1",
          "reproducedL64": "3",
          "previousCandidate": "22",
          "newLeft256": "49",
          "candidate": "52",
          "saving": "216410766037381714733442437529600000",
          "improvedIntervals": 7
        },
        {
          "type": "4,3,2,2,2,1,1,1,1,1,1,1",
          "index": 34,
          "U": "1",
          "reproducedL64": "12653475018922",
          "previousCandidate": "21817263797670",
          "newLeft256": "19208394435669",
          "candidate": "21827666315165",
          "saving": "71467199359054447984372514856416145408000000",
          "improvedIntervals": 80
        },
        {
          "type": "3,3,3,2,2,1,1,1,1,1,1,1",
          "index": 35,
          "U": "1",
          "reproducedL64": "5982904794253",
          "previousCandidate": "10311945592033",
          "newLeft256": "9079469055125",
          "candidate": "10316775545924",
          "saving": "22121778232307777027069678920013035929600000",
          "improvedIntervals": 78
        },
        {
          "type": "5,3,1,1,1,1,1,1,1,1,1,1,1,1",
          "index": 36,
          "U": "120177169025980242290626",
          "reproducedL64": "3160467543286925843026718",
          "previousCandidate": "4050328598191181775237733",
          "newLeft256": "3817916839680712399941736",
          "candidate": "4052554321957668392390421",
          "saving": "8803983761968764825250314002057617566156041394585600000",
          "improvedIntervals": 142
        },
        {
          "type": "4,2,2,2,2,2,1,1,1,1,1,1",
          "index": 37,
          "U": "1",
          "reproducedL64": "132896934",
          "previousCandidate": "232152969",
          "newLeft256": "203776441",
          "candidate": "232251421",
          "saving": "355101212298538409648947914327736320000",
          "improvedIntervals": 49
        },
        {
          "type": "5,3,2,1,1,1,1,1,1,1,1,1,1",
          "index": 38,
          "U": "173892009352863775",
          "reproducedL64": "8300591806244662196243",
          "previousCandidate": "12257141562899504652027",
          "newLeft256": "11180687613726009300986",
          "candidate": "12264513253002189766528",
          "saving": "25660062594821708653663187651417410282980568006656000",
          "improvedIntervals": 125
        },
        {
          "type": "4,3,3,1,1,1,1,1,1,1,1,1,1",
          "index": 39,
          "U": "8188886824009719",
          "reproducedL64": "1989218194346483146370",
          "previousCandidate": "2900189444007639258413",
          "newLeft256": "2653149878090655897254",
          "candidate": "2901881790407987298063",
          "saving": "4909063588782059975191646748346202081951342592000000",
          "improvedIntervals": 125
        }
      ],
      "states": 7095732,
      "pairedTerms": 7002059
    }
  ]
}
```

Exact density numerators and downward 12-place floors:
```json
[
  {
    "r": 14,
    "q": 48,
    "states": 2288268,
    "pairedTerms": 2270838,
    "strict": 27,
    "types": 28,
    "saving": "4452479168040306501685535413351397490819840",
    "numerator": "316766425913239059061356401504571885266414221640522592",
    "denominator": "344649238497994142121984000000000000000000000000000000",
    "lower12": "919098000313"
  },
  {
    "r": 20,
    "q": 88,
    "states": 7095732,
    "pairedTerms": 7002059,
    "strict": 28,
    "types": 28,
    "saving": "108336664411671379272914028584756255249066283215982268416000",
    "numerator": "739287313848070528308884777539801914045532291493743467124017313869600",
    "denominator": "775627936381895764407110123826159026176000000000000000000000000000000",
    "lower12": "953146836480"
  }
]
```
