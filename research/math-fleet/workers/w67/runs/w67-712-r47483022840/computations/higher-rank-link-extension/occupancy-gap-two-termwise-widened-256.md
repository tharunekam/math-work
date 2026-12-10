# Gap-two termwise integration of the previously dyadically refined types

Disjoint lower strand. Use the termwise log-concavity theorem already proved in occupancy-termwise-log-concave-integration.md: on each interval the rational logarithmic mean of two directed lower endpoint term values gives a lower bound on the average of that term. Sum these bounds and take the maximum with the directed left sum. At 256 intervals, compare with the pinned 1024-bin selected-retention values for exactly the same sixteen types; credit only positive differences, never double-count. The preceding entire missing numerator and L1024 values are pinned, not independently replayed in this run. Same q and selection probabilities; no new all-rank theorem, exact limiting value, Lean verdict or global optimum claimed.

Inputs: 03861eff2baa73e4eb662049bc66e309ff0bbfe5, 73ab7fca677f3aced37e633703d64224a0e3ecfd. The term evaluator is taken from 294a8c96dbcbe8a7bed3b59ead0ab5492ef36855. Executed V8 replay follows; pass the two input Markdown files in order.

```js
function replay(input,old){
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
function mean(a,b){if(!a||!b)return 0n;return 6n*a*b*(a+b)/(a*a+10n*a*b+b*b)}

let results=[];
for(let prev of old.results){let row=input.find(x=>x[0]===prev.r&&x[1]===prev.g),[r,g,q]=row,lit=row[7],den=BigInt(q)**BigInt(r),rank=new Map(),cache=new Map();for(let [t,p]of Object.entries(lit)){let a=parse(t),W=w(a,r);rank.set(t,{a,t,w:W,W:W*labels(a,q),p:BigInt(p)*S/P})}const get=(t,g)=>{let k=g+":"+t;if(!cache.has(k))cache.set(k,children(t,g));return cache.get(k)};
let saving=0n,details=[],start=states,startPairs=pairs;
for(let a0 of prev.details){let a=rank.get(a0.type),A=[...a.a,...Array(q-a.a.length).fill(0)],z=classes(A,get);
const val=j=>evalTerms(z,rank,c=>{if(c.w===a.w&&(c.p*BigInt(j))%BigInt(D))throw Error("nonexact priority");return c.w<a.w?S-c.p:c.w===a.w?S-c.p*BigInt(j)/BigInt(D):S});
let left=val(0),n=0n,improved=0;
for(let j=0;j<D;j++){let right=val(j+1),termSum=0n;for(let [k,x]of left.terms){let y=right.terms.get(k);if(y){pairs++;termSum+=mean(x,y)}}if(termSum>left.total)improved++;n+=termSum>left.total?termSum:left.total;left=right}
let candidate=a.p*(n/BigInt(D))/S,baseline=BigInt(a0.L1024),delta=candidate>baseline?a.W*(candidate-baseline):0n;saving+=delta;details.push({type:a.t,pinned1024:String(baseline),candidate:String(candidate),saving:String(delta),improvedIntervals:improved})}
let upper=BigInt(prev.upperNumerator)-saving;if(BigInt(prev.upperDenominator)!==den*S||upper<0n)throw Error("denominator");results.push({r,g,q,previous:prev.lower,lower:Number((den*S-upper)*P/(den*S)),upperNumerator:String(upper),upperDenominator:String(den*S),saving:String(saving),details,states:states-start,pairedTerms:pairs-startPairs})}
return {scale:String(S),priorityBins:D,results};}

const fs=require('node:fs');
const inp=JSON.parse(fs.readFileSync(process.argv[2],'utf8').split('\n').find(x=>x.startsWith('const input=')).slice(12,-1));
const old=JSON.parse(fs.readFileSync(process.argv[3],'utf8').split('\x60\x60\x60json\n')[1].split('\n\x60\x60\x60')[0]);
console.log(JSON.stringify(replay(inp,old),null,2));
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
      "previous": 919097890,
      "lower": 919097993,
      "upperNumerator": "27882814976318355893651273139489538922287815255711648",
      "upperDenominator": "344649238497994142121984000000000000000000000000000000",
      "saving": "35378562388406271083634732794177780510163302400",
      "details": [
        {
          "type": "3,2,1,1,1,1,1,1,1,1,1",
          "pinned1024": "35244709119447315810273864",
          "candidate": "35584507364532938074906425",
          "saving": "6135601142699032180218554231514294106134528000",
          "improvedIntervals": 215
        },
        {
          "type": "3,1,1,1,1,1,1,1,1,1,1,1",
          "pinned1024": "352568684369397871599700484",
          "candidate": "354769760544194108002011507",
          "saving": "26736841131030782078509023973573222472044953600",
          "improvedIntervals": 220
        },
        {
          "type": "3,2,2,1,1,1,1,1,1,1",
          "pinned1024": "479581889843386371110693",
          "candidate": "485838746755448512869984",
          "saving": "53515688821250661938147165872091809486848000",
          "improvedIntervals": 206
        },
        {
          "type": "2,2,2,2,1,1,1,1,1,1",
          "pinned1024": "3380424186509742511968",
          "candidate": "3430148216197870276117",
          "saving": "372133927623258166455139900573095660288000",
          "improvedIntervals": 197
        },
        {
          "type": "3,2,2,2,1,1,1,1,1",
          "pinned1024": "468951664914897010481",
          "candidate": "476079417231167684937",
          "saving": "10942358251996967945114877505389379584000",
          "improvedIntervals": 192
        },
        {
          "type": "4,2,1,1,1,1,1,1,1,1",
          "pinned1024": "24660546744027424422767315",
          "candidate": "24910533864947122439656541",
          "saving": "267271434373622825311594217733717223266816000",
          "improvedIntervals": 213
        },
        {
          "type": "4,1,1,1,1,1,1,1,1,1,1",
          "pinned1024": "359485510901385718858096660",
          "candidate": "361836993160494132994390422",
          "saving": "2122988780060736526761106619328734813661388800",
          "improvedIntervals": 219
        },
        {
          "type": "3,3,1,1,1,1,1,1,1,1",
          "pinned1024": "8925350259413752711871998",
          "candidate": "9012281467480987992452657",
          "saving": "61961135134971555761906331377641600528896000",
          "improvedIntervals": 213
        }
      ],
      "states": 1257214,
      "pairedTerms": 1248303
    },
    {
      "r": 20,
      "g": 2,
      "q": 88,
      "previous": 953146743,
      "lower": 953146794,
      "upperNumerator": "36340654976557558799824107659448005606742673100754637075822553010400",
      "upperDenominator": "775627936381895764407110123826159026176000000000000000000000000000000",
      "saving": "39365398527202006338171031024253457655599956551728842342400000",
      "details": [
        {
          "type": "2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1",
          "pinned1024": "1559183606336877871443",
          "candidate": "1600027461204398902573",
          "saving": "1636404050628461169249728548656617113178593297704960000000",
          "improvedIntervals": 118
        },
        {
          "type": "3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1",
          "pinned1024": "23050644853013642850662715",
          "candidate": "23346964887050696062816730",
          "saving": "10019468035812803195402325899526634070415680491286298624000000",
          "improvedIntervals": 145
        },
        {
          "type": "3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1",
          "pinned1024": "369987888430558892886932",
          "candidate": "377335853735837075974727",
          "saving": "181166357785478092198397491436941163242265427452682240000000",
          "improvedIntervals": 131
        },
        {
          "type": "3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1",
          "pinned1024": "201875527283812736043582539",
          "candidate": "203503327446704108955358403",
          "saving": "28734535243649523778462913554832020564239941641350178406400000",
          "improvedIntervals": 157
        },
        {
          "type": "3,2,2,2,1,1,1,1,1,1,1,1,1,1,1",
          "pinned1024": "278442301675306378423",
          "candidate": "286052120211810910602",
          "saving": "66824427197688901843280895145181388099738341523456000000",
          "improvedIntervals": 114
        },
        {
          "type": "2,2,2,2,2,1,1,1,1,1,1,1,1,1,1",
          "pinned1024": "87927105586394026",
          "candidate": "90696005076167006",
          "saving": "20059591463932716336415635314377141857544249344000000",
          "improvedIntervals": 96
        },
        {
          "type": "4,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1",
          "pinned1024": "17999300998100782466546143",
          "candidate": "18242630290251405839011282",
          "saving": "428525641064018135781585794858481359568931133667151872000000",
          "improvedIntervals": 145
        },
        {
          "type": "3,2,2,2,2,1,1,1,1,1,1,1,1,1",
          "pinned1024": "6785745488740459",
          "candidate": "7001944752208146",
          "saving": "352765522321998937739943385254717668789053440000000",
          "improvedIntervals": 90
        }
      ],
      "states": 2707238,
      "pairedTerms": 2674648
    }
  ]
}
```
