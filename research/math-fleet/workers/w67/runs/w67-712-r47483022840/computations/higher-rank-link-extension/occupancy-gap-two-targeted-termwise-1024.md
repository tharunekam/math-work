# Targeted 1024-bin lower-density refinement

W67 lower strand. Select the three largest weighted incremental savings from the preceding 256-bin receipt for each rank, using its actual saved numerator (not a search for optimal probabilities). Reproduce each selected 256-bin candidate exactly, then recompute at 1024 bins with the identical termwise order-two rational mean and probability/fibre parameters. Credit only additional positive savings. Earlier whole numerators and unselected contributions remain pinned dependencies. No Lean verdict or new density equality claimed. This is a targeted mesh refinement, not an application of the all-order quadrature theorem.

Pinned inputs in CLI order (same directory):
- occupancy-full-partition-harris.md (blob 03861eff2baa73e4eb662049bc66e309ff0bbfe5)
- occupancy-gap-two-widened-coverage.md (blob 5c291571dad7564ffe058880ae42c9167b064d98)
- occupancy-gap-two-termwise-order2-512.md (blob af52c4573accd5500e871d85b9b5ecbd1a6096ae)
- occupancy-gap-two-remaining-termwise-256.md (blob 174d95e1f1602a7d7a27d7ca433838bd29046da9)

## Literal replay
```js
function replay(input,widened,latest,previous,D){
const S=10n**30n,P=10n**9n,fac=[1n];for(let i=1;i<=100;i++)fac.push(fac[i-1]*BigInt(i));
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
let chosen=previous.results.find(x=>x.r===r&&x.g===g).details.slice().sort((a,b)=>BigInt(a.saving)>BigInt(b.saving)?-1:BigInt(a.saving)<BigInt(b.saving)?1:0).slice(0,3);let roster=widened.results.find(x=>x.r===r&&x.g===g).details.filter(x=>chosen.some(t=>t.type===x.type));
let saving=0n,details=[],start=states,startPairs=pairs;
for(let a0 of roster){let a=rank.get(a0.type),A=[...a.a,...Array(q-a.a.length).fill(0)],z=classes(A,get);
const val=j=>evalTerms(z,rank,c=>{if(c.w===a.w&&(c.p*BigInt(j))%BigInt(D))throw Error("nonexact priority");return c.w<a.w?S-c.p:c.w===a.w?S-c.p*BigInt(j)/BigInt(D):S});
let left=val(0),n=0n,base=0n,improved=0;
for(let j=0;j<D;j++){base+=left.total;let right=val(j+1),termSum=0n;for(let [k,x]of left.terms){let y=right.terms.get(k);if(y){pairs++;termSum+=mean(x,y)}}if(termSum>left.total)improved++;n+=termSum>left.total?termSum:left.total;left=right}
let candidate=a.p*(n/BigInt(D))/S,baseline=a.p*(base/BigInt(D))/S,U=BigInt(a0.U);
let old=previous.results.find(x=>x.r===r&&x.g===g).details.find(x=>x.type===a0.type); if(!old||old.U!==String(U)||old.reproducedL64!==a0.L64)throw Error("previous pin mismatch"); const oldCandidate=BigInt(old.candidate); if(D===256&&candidate!==oldCandidate)throw Error('old selected candidate mismatch '+a.t);if(candidate<oldCandidate)candidate=oldCandidate;
let oldCredit=oldCandidate>U?oldCandidate-U:0n,newCredit=candidate>U?candidate-U:0n;
let delta=newCredit>oldCredit?a.W*(newCredit-oldCredit):0n;saving+=delta;details.push({type:a.t,index:a0.index,U:String(U),reproducedL64:old.reproducedL64,previousCandidate:old.candidate,newLeft:String(baseline),candidate:String(candidate),saving:String(delta),improvedIntervals:improved})}
let prior=previous.results.find(x=>x.r===r&&x.g===g);let upper=BigInt(prior.upperNumerator)-saving;if(BigInt(prev.upperDenominator)!==den*S||upper<0n)throw Error("denominator");results.push({r,g,q,previous:prior.lower,lower:Number((den*S-upper)*P/(den*S)),upperNumerator:String(upper),upperDenominator:String(den*S),saving:String(saving),details,states:states-start,pairedTerms:pairs-startPairs})}
return {scale:String(S),priorityBins:D,results};}

const fs=require("node:fs");
const docs=process.argv.slice(2).map(p=>fs.readFileSync(p,"utf8"));
const receipt=s=>JSON.parse(s.split("\x60\x60\x60json\n")[1].split("\n\x60\x60\x60")[0]);
const input=JSON.parse(docs[0].split("\n").find(x=>x.startsWith("const input=")).slice(12,-1)),widened=receipt(docs[1]),latest=receipt(docs[2]),previous=receipt(docs[3]);
const base=replay(input,widened,latest,previous,256);if(base.results.some(x=>x.saving!=="0"))throw Error("baseline");
const next=replay(input,widened,latest,previous,1024);
for(const x of next.results){const den=BigInt(x.upperDenominator);x.lower15=String((den-BigInt(x.upperNumerator))*10n**15n/den);const prev=previous.results.find(y=>x.r===y.r);x.previous15=String((den-BigInt(prev.upperNumerator))*10n**15n/den);if(BigInt(x.upperNumerator)>=BigInt(prev.upperNumerator))throw Error("no gain")}
console.log(JSON.stringify({baseline:base,next},null,2));
```

## Executed receipt
```json
{
  "baseline": {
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
        "saving": "0",
        "details": [
          {
            "type": "5,1,1,1,1,1,1,1,1,1",
            "index": 19,
            "U": "60427445384455869541108139",
            "reproducedL64": "315048185640682087165408901",
            "previousCandidate": "352674447097195877990014670",
            "newLeft": "343088534040353121621307253",
            "candidate": "352674447097195877990014670",
            "saving": "0",
            "improvedIntervals": 219
          },
          {
            "type": "5,2,1,1,1,1,1,1,1",
            "index": 20,
            "U": "50115425121100072963058",
            "reproducedL64": "14149590170160664826973938",
            "previousCandidate": "16872131217308137691070991",
            "newLeft": "16165660375405157365296592",
            "candidate": "16872131217308137691070991",
            "saving": "0",
            "improvedIntervals": 212
          },
          {
            "type": "6,1,1,1,1,1,1,1,1",
            "index": 29,
            "U": "45195051122111308235327594",
            "reproducedL64": "320931281075280865121950455",
            "previousCandidate": "361135118943717799183057851",
            "newLeft": "350876711678624344815498249",
            "candidate": "361135118943717799183057851",
            "saving": "0",
            "improvedIntervals": 218
          }
        ],
        "states": 379053,
        "pairedTerms": 376457
      },
      {
        "r": 20,
        "g": 2,
        "q": 88,
        "previous": 953146836,
        "lower": 953146836,
        "upperNumerator": "36340622533825236098225346286357112130467708506256532875982686130400",
        "upperDenominator": "775627936381895764407110123826159026176000000000000000000000000000000",
        "saving": "0",
        "details": [
          {
            "type": "3,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1",
            "index": 13,
            "U": "619696577729850587406731",
            "reproducedL64": "6470215973259961826567284",
            "previousCandidate": "8093347202346333335227176",
            "newLeft": "7669350388625846919970139",
            "candidate": "8093347202346333335227176",
            "saving": "0",
            "improvedIntervals": 145
          },
          {
            "type": "4,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1",
            "index": 15,
            "U": "73686848615837436459378618",
            "reproducedL64": "178717026556110436967733623",
            "previousCandidate": "205526216655589814565853126",
            "newLeft": "198679266542921749778335399",
            "candidate": "205526216655589814565853126",
            "saving": "0",
            "improvedIntervals": 156
          },
          {
            "type": "5,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1",
            "index": 25,
            "U": "65930835313005387542839528",
            "reproducedL64": "172632483446034526361590912",
            "previousCandidate": "199425404927107317294777957",
            "newLeft": "192574599898070510030596278",
            "candidate": "199425404927107317294777957",
            "saving": "0",
            "improvedIntervals": 155
          }
        ],
        "states": 862675,
        "pairedTerms": 854872
      }
    ]
  },
  "next": {
    "scale": "1000000000000000000000000000000",
    "priorityBins": 1024,
    "results": [
      {
        "r": 14,
        "g": 2,
        "q": 48,
        "previous": 919098000,
        "lower": 919098000,
        "upperNumerator": "27882812583406673712147991090633324505482412445467808",
        "upperDenominator": "344649238497994142121984000000000000000000000000000000",
        "saving": "1348409348479607404794790228103365914009600",
        "details": [
          {
            "type": "5,1,1,1,1,1,1,1,1,1",
            "index": 19,
            "U": "60427445384455869541108139",
            "reproducedL64": "315048185640682087165408901",
            "previousCandidate": "352674447097195877990014670",
            "newLeft": "350286384631329616547117748",
            "candidate": "352700612617551776848331142",
            "saving": "1243316701174241121352913385517928538931200",
            "improvedIntervals": 870
          },
          {
            "type": "5,2,1,1,1,1,1,1,1",
            "index": 20,
            "U": "50115425121100072963058",
            "reproducedL64": "14149590170160664826973938",
            "previousCandidate": "16872131217308137691070991",
            "newLeft": "16694854324855642295200576",
            "candidate": "16873407571640803936959060",
            "saving": "55983692814118147563936534391598748057600",
            "improvedIntervals": 844
          },
          {
            "type": "6,1,1,1,1,1,1,1,1",
            "index": 29,
            "U": "45195051122111308235327594",
            "reproducedL64": "320931281075280865121950455",
            "previousCandidate": "361135118943717799183057851",
            "newLeft": "358577705125812851810525001",
            "candidate": "361161989808580135853428199",
            "saving": "49108954491248135877940308193838627020800",
            "improvedIntervals": 869
          }
        ],
        "states": 1512267,
        "pairedTerms": 1509671,
        "lower15": "919098000317882",
        "previous15": "919098000313970"
      },
      {
        "r": 20,
        "g": 2,
        "q": 88,
        "previous": 953146836,
        "lower": 953146836,
        "upperNumerator": "36340622500301738961794923791169742131827956532443429070486325170400",
        "upperDenominator": "775627936381895764407110123826159026176000000000000000000000000000000",
        "saving": "33523497136430422495187369998639751973813103805496360960000",
        "details": [
          {
            "type": "3,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1",
            "index": 13,
            "U": "619696577729850587406731",
            "reproducedL64": "6470215973259961826567284",
            "previousCandidate": "8093347202346333335227176",
            "newLeft": "7987229053098016050421491",
            "candidate": "8094707948397638877428132",
            "saving": "1597600707549517642559462793237328424328303375777792000000",
            "improvedIntervals": 575
          },
          {
            "type": "4,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1",
            "index": 15,
            "U": "73686848615837436459378618",
            "reproducedL64": "178717026556110436967733623",
            "previousCandidate": "205526216655589814565853126",
            "newLeft": "203827149838684027385271215",
            "candidate": "205555161911845498065069690",
            "saving": "30585182038135336283401501665396740041677082393146163200000",
            "improvedIntervals": 622
          },
          {
            "type": "5,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1",
            "index": 25,
            "U": "65930835313005387542839528",
            "reproducedL64": "172632483446034526361590912",
            "previousCandidate": "199425404927107317294777957",
            "newLeft": "197724581670141304088222591",
            "candidate": "199453953546992661859009824",
            "saving": "1340714390745568569226405540005683507807718036572405760000",
            "improvedIntervals": 622
          }
        ],
        "states": 3439386,
        "pairedTerms": 3431554,
        "lower15": "953146836523422",
        "previous15": "953146836480200"
      }
    ]
  }
}
```
