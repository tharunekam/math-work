# Gap-two 512-bin higher-order termwise refinement

Disjoint lower construction. Exact source inputs (Git blobs): 03861eff2baa73e4eb662049bc66e309ff0bbfe5, 73ab7fca677f3aced37e633703d64224a0e3ecfd, 340e2216da5834494e31da09d64bd7da4b603988. First execute the unmodified 256-bin replay from the third input with the first and second inputs; its whole JSON receipt reproduced exactly, including all sixteen candidates and both whole numerators. Then use 512 intervals and the order-two rational logarithmic-mean bound already proved in the earlier higher-order log mean note: with s=a+b,d=a-b,v=s*s-d*d, R2=15*s^3*v/(2*(15*s^2*v+5*d^2*v+3*d^4)). If either endpoint is zero use zero. Compare each directed integral against the previously credited candidate, credit only positive increments. Same q,p; this numerical improvement is due to mesh and mean order, not the new degree-capped Bernstein theorem. The original whole numerator before the 256-bin certificate remains a pinned dependency; no root or Lean proof claimed.

```js
function replay(input,old){
const S=10n**30n,P=10n**9n,D=512,fac=[1n];for(let i=1;i<=100;i++)fac.push(fac[i-1]*BigInt(i));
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
for(let prev of old.results){let row=input.find(x=>x[0]===prev.r&&x[1]===prev.g),[r,g,q]=row,lit=row[7],den=BigInt(q)**BigInt(r),rank=new Map(),cache=new Map();for(let [t,p]of Object.entries(lit)){let a=parse(t),W=w(a,r);rank.set(t,{a,t,w:W,W:W*labels(a,q),p:BigInt(p)*S/P})}const get=(t,g)=>{let k=g+":"+t;if(!cache.has(k))cache.set(k,children(t,g));return cache.get(k)};
let saving=0n,details=[],start=states,startPairs=pairs;
for(let a0 of prev.details){let a=rank.get(a0.type),A=[...a.a,...Array(q-a.a.length).fill(0)],z=classes(A,get);
const val=j=>evalTerms(z,rank,c=>{if(c.w===a.w&&(c.p*BigInt(j))%BigInt(D))throw Error("nonexact priority");return c.w<a.w?S-c.p:c.w===a.w?S-c.p*BigInt(j)/BigInt(D):S});
let left=val(0),n=0n,improved=0;
for(let j=0;j<D;j++){let right=val(j+1),termSum=0n;for(let [k,x]of left.terms){let y=right.terms.get(k);if(y){pairs++;termSum+=mean(x,y)}}if(termSum>left.total)improved++;n+=termSum>left.total?termSum:left.total;left=right}
let candidate=a.p*(n/BigInt(D))/S,baseline=BigInt(a0.candidate),delta=candidate>baseline?a.W*(candidate-baseline):0n;saving+=delta;details.push({type:a.t,pinned256:String(baseline),candidate:String(candidate),saving:String(delta),improvedIntervals:improved})}
let upper=BigInt(prev.upperNumerator)-saving;if(BigInt(prev.upperDenominator)!==den*S||upper<0n)throw Error("denominator");results.push({r,g,q,previous:prev.lower,lower:Number((den*S-upper)*P/(den*S)),upperNumerator:String(upper),upperDenominator:String(den*S),saving:String(saving),details,states:states-start,pairedTerms:pairs-startPairs})}
return {scale:String(S),priorityBins:D,results};}

const fs=require('node:fs');
const inp=JSON.parse(fs.readFileSync(process.argv[2],'utf8').split('\n').find(x=>x.startsWith('const input=')).slice(12,-1));
const prev=JSON.parse(fs.readFileSync(process.argv[3],'utf8').split('\x60\x60\x60json\n')[1].split('\n\x60\x60\x60')[0]);
console.log(JSON.stringify(replay(inp,prev),null,2));
```

## Executed receipt

```json
{
  "scale": "1000000000000000000000000000000",
  "priorityBins": 512,
  "results": [
    {
      "r": 14,
      "g": 2,
      "q": 48,
      "previous": 919097993,
      "lower": 919097994,
      "upperNumerator": "27882814664081755003757915525492606133268155207020448",
      "upperDenominator": "344649238497994142121984000000000000000000000000000000",
      "saving": "312236600889893357613996932789019660048691200",
      "details": [
        {
          "type": "3,2,1,1,1,1,1,1,1,1,1",
          "pinned256": "35584507364532938074906425",
          "candidate": "35586747215977789385149195",
          "saving": "40444102591062121965102063440717556264960000",
          "improvedIntervals": 428
        },
        {
          "type": "3,1,1,1,1,1,1,1,1,1,1,1",
          "pinned256": "354769760544194108002011507",
          "candidate": "354790362215355347119333049",
          "saving": "250251951831145037595822299995037407319654400",
          "improvedIntervals": 439
        },
        {
          "type": "3,2,2,1,1,1,1,1,1,1",
          "pinned256": "485838746755448512869984",
          "candidate": "485868413200859623105582",
          "saving": "253740861165122187083577142206679609344000",
          "improvedIntervals": 410
        },
        {
          "type": "2,2,2,2,1,1,1,1,1,1",
          "pinned256": "3430148216197870276117",
          "candidate": "3430341924205073354747",
          "saving": "1449707957795852359463411368434178560000",
          "improvedIntervals": 394
        },
        {
          "type": "3,2,2,2,1,1,1,1,1",
          "pinned256": "476079417231167684937",
          "candidate": "476104663854655101951",
          "saving": "38758024492795412247991977335402496000",
          "improvedIntervals": 382
        },
        {
          "type": "4,2,1,1,1,1,1,1,1,1",
          "pinned256": "24910533864947122439656541",
          "candidate": "24912085120748893670659751",
          "saving": "1658510893259108893659736315009599183360000",
          "improvedIntervals": 425
        },
        {
          "type": "4,1,1,1,1,1,1,1,1,1,1",
          "pinned256": "361836993160494132994390422",
          "candidate": "361858305680444704172296104",
          "saving": "19241582858906508185098777930083468347596800",
          "improvedIntervals": 438
        },
        {
          "type": "3,3,1,1,1,1,1,1,1,1",
          "pinned256": "9012281467480987992452657",
          "candidate": "9012821934250263374463162",
          "saving": "385223388373170139458766562619179742720000",
          "improvedIntervals": 425
        }
      ],
      "states": 2509952,
      "pairedTerms": 2501041
    },
    {
      "r": 20,
      "g": 2,
      "q": 88,
      "previous": 953146794,
      "lower": 953146795,
      "upperNumerator": "36340654464656832511476313139855119617802518638131405580745689010400",
      "upperDenominator": "775627936381895764407110123826159026176000000000000000000000000000000",
      "saving": "511900726288347794519592885988940154462623231495076864000000",
      "details": [
        {
          "type": "2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1",
          "pinned256": "1600027461204398902573",
          "candidate": "1600325339938794277958",
          "saving": "11934475067099781592387871405108649448244472529920000000",
          "improvedIntervals": 234
        },
        {
          "type": "3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1",
          "pinned256": "23346964887050696062816730",
          "candidate": "23350127834930781754324065",
          "saving": "106948743058991613089071823980826904257005903880257536000000",
          "improvedIntervals": 291
        },
        {
          "type": "3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1",
          "pinned256": "377335853735837075974727",
          "candidate": "377397707288043808046417",
          "saving": "1525018464817497684236915170573420107340618664263680000000",
          "improvedIntervals": 263
        },
        {
          "type": "3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1",
          "pinned256": "203503327446704108955358403",
          "candidate": "203525929635774582950837317",
          "saving": "398982266518242985896179295057964456947382146350442086400000",
          "improvedIntervals": 314
        },
        {
          "type": "3,2,2,2,1,1,1,1,1,1,1,1,1,1,1",
          "pinned256": "286052120211810910602",
          "candidate": "286104484632696563891",
          "saving": "459829943964708413519599575992497738259965034496000000",
          "improvedIntervals": 226
        },
        {
          "type": "2,2,2,2,2,1,1,1,1,1,1,1,1,1,1",
          "pinned256": "90696005076167006",
          "candidate": "90712902500080128",
          "saving": "122415212882250677085112847116436362803833241600000",
          "improvedIntervals": 192
        },
        {
          "type": "4,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1",
          "pinned256": "18242630290251405839011282",
          "candidate": "18245147080956566684919485",
          "saving": "4432303816859850976454570280065831987317097872134144000000",
          "improvedIntervals": 288
        },
        {
          "type": "3,2,2,2,2,1,1,1,1,1,1,1,1,1",
          "pinned256": "7001944752208146",
          "candidate": "7003176356258419",
          "saving": "2009569501393696943415592899954597486581760000000",
          "improvedIntervals": 180
        }
      ],
      "states": 5398223,
      "pairedTerms": 5365632
    }
  ]
}
```
