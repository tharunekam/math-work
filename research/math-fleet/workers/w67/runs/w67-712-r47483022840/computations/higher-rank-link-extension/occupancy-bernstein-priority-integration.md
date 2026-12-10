# All-rank Bernstein priority integration and endpoint refinement

Disjoint W67 repeated-fibre lower construction; root IN_PROGRESS. For either conditional branch (selected or absent), fix all independent initial selections and all lower-weight blocking statuses. The only dependence on the central uniform priority y is the set of eligible tied competitors whose independent uniform priorities are at most y. The failure indicator is increasing in that set. If there are at most M possible tied blockers (including deterministic dummy bits if necessary), then its conditional failure probability is a Bernstein polynomial of degree M, with coefficient at j equal to the mean failure indicator on uniform j-subsets of the M bits, averaged over the fixed statuses. Coefficients are nondecreasing by the random-permutation coupling. In particular its exact integral is the mean of the M+1 coefficients, because the central priority's rank among M independent uniforms is uniform. This applies to all finite weighted parent-child incidence systems, not merely gap two.

More generally, on an interval [l,u], condition on all initial selections and on each tied competitor's priority lying below l, inside the interval, or above u. The priorities of the at most M switching blockers are still independent uniforms in that interval. If failure already occurs at l it persists; if it occurs at u but not l it occurs at the relative point t whenever all switching blockers have switched, with probability at least t^M. Thus F(l+t(u-l)) >= F(l)+t^M(F(u)-F(l)). Integrating and summing D equal intervals yields integral F >= (sum of F(j/D), j=0..D-1)/D + (F(1)-F(0))/(D(M+1)). The correction is nonnegative, no convexity assumption required. Exact Bernstein integration may be expensive but this bound is cheap once the endpoints are computed.

For gap two, M is counted exactly as the sum over singleton, loop, and unordered pair excess classes of the number of equal-weight competitors with positive selection probability, multiplied by their coordinate-group multiplicity. Retain the four previously improved selected types for each rank, the existing q,p, and the previous upper numerator dependency. Recompute the 64-bin selected savings exactly; use 128 bins and the endpoint correction with directed arithmetic at scale 10^30. Subtract only the certified difference, avoiding double counting. Exhaustive small monotone Boolean functions test the endpoint kernel and integral bound. No exact limiting-density solution, global optimum, literature priority, explicit large cover, or Lean verdict claimed.

Dependencies: 03861eff2baa73e4eb662049bc66e309ff0bbfe5 (full-partition input), 44d2b1cfbb5ceda0971d7d0ac9bffe151a9c22cf (previous exact selected-retention certificate).

## Literal replay (Node.js)
```js
function replay(input,old){
const S=10n**30n,P=10n**9n,D=128,fac=[1n];for(let i=1;i<=100;i++)fac.push(fac[i-1]*BigInt(i));
const ceil=(a,b)=>(a+b-1n)/b,bin=(n,k)=>fac[n]/fac[k]/fac[n-k],key=a=>a.filter(x=>x>0).sort((a,b)=>b-a).join(","),parse=t=>t?t.split(",").map(Number):[],add=(m,k,n=1n)=>m.set(k,(m.get(k)||0n)+n);
const hist=a=>{let m=new Map();for(let v of a)add(m,v);return [...m].map(([v,n])=>[v,Number(n)])},w=(a,r)=>fac[r]/a.reduce((x,v)=>x*fac[v],1n);
function labels(a,q){let v=fac[q]/fac[q-a.length];for(let [,m]of hist(a))v/=fac[m];return v}
function children(t,g){let a=parse(t),m=new Map();for(let i=0;i<a.length;i++){if(g===1||a[i]>=2){let b=a.slice();b[i]-=g;add(m,key(b))}if(g===2)for(let j=i+1;j<a.length;j++){let b=a.slice();b[i]--;b[j]--;add(m,key(b))}}return m}
function minus(h,...subs){let m=new Map(h);for(let sub of subs)for(let [t,n]of sub){let z=(m.get(t)||0n)-n;if(z<0n)throw Error("negative class");if(z)m.set(t,z);else m.delete(t)}return m}
const mul=(a,b,up)=>up?ceil(a*b,S):a*b/S;
function pow(a,n,up=false){let v=S;for(;n;n=Math.floor(n/2)){if(n%2)v=mul(v,a,up);if(n>=2)a=mul(a,a,up)}return v}
function classes(A,get){let central=new Map([[key(A),1n]]),groups=hist(A).map(([v,m])=>({v,m,idx:A.map((x,i)=>x===v?i:-1).filter(i=>i>=0)}));
const ext=(i,j)=>{let b=A.slice();b[i]++;if(j!==undefined)b[j]++;return key(b)};
const single=groups.map(g=>minus(get(ext(g.idx[0]),1),central)),loop=[],pair=groups.map(()=>[]);
for(let i=0;i<groups.length;i++){let g=groups[i],v=g.idx[0];loop[i]=minus(get(ext(v,v),2),central,single[i]);for(let j=0;j<=i;j++){let h=groups[j];if(i===j&&g.m<2){pair[i][j]=null;continue}let u=i===j?g.idx[1]:h.idx[0];pair[i][j]=minus(get(ext(v,u),2),central,single[i],single[j])}}
return {groups,single,loop,pair};}
let states=0;
function evalFailure(z,rank,f,up){let {groups,single,loop,pair}=z;function prob(H,u){let v=S;for(let [t,n]of H){v=mul(v,pow(f(rank.get(t)),Number(n),u),u);if(!v)break}return v}
let order=groups.map((_,i)=>i).sort((i,j)=>groups[i].m-groups[j].m),local=[],cross=[];
for(let i of order){let m=groups[i].m,live=prob(single[i],up),dead=S-prob(single[i],!up),l=S-prob(loop[i],!up),pa=pair[i][i]?S-prob(pair[i][i],!up):S;local[i]=[];
for(let c=0;c<=m;c++){let v=bin(m,c)*mul(pow(live,c,up),pow(dead,m-c,up),up);v=mul(v,pow(l,c,up),up);v=mul(v,pow(pa,c*(c-1)/2,up),up);local[i][c]=v}
cross[i]=[];for(let h of order.filter(h=>h<i)){let v=S-prob(pair[i][h],!up),n=m*groups[h].m,arr=[S];for(let c=1;c<=n;c++)arr.push(mul(arr[c-1],v,up));cross[i][h]=arr}}
let counts=Array(groups.length).fill(0);
function sum(pos,weight){if(!weight)return 0n;if(pos===order.length){states++;return weight}let i=order[pos],out=0n;for(let c=0;c<local[i].length;c++){let v=mul(weight,local[i][c],up);if(!v)continue;for(let h=0;h<pos&&v;h++){let l=order[h];v=mul(v,cross[Math.max(i,l)][Math.min(i,l)][c*counts[l]],up)}counts[i]=c;out+=sum(pos+1,v)}return out}
let v=sum(0,S);if(!up&&v>S)throw Error("lower probability >1");return v>S?S:v;}
let tests=0;
// Exhaust every monotone Boolean function on <=3 bits, including constants.
// At t=1/2, integral inequality kernel: f(t)>=f(0)+t^M(f(1)-f(0)).
for(let m=0;m<=3;m++){let N=2**m;for(let mask=0;mask<2**N;mask++){let good=true;for(let i=0;i<N;i++)for(let j=0;j<N;j++)if((i&j)===i&&(mask>>i&1)>(mask>>j&1))good=false;if(!good)continue;let h=0,coeff=Array(m+1).fill(0);for(let i=0;i<N;i++)if(mask>>i&1){h++;coeff[i.toString(2).replace(/0/g,"").length]++}if(h<N*(mask&1)+((mask>>(N-1)&1)-(mask&1)))throw Error("kernel");let integral=0n;for(let j=0;j<=m;j++)integral+=BigInt(coeff[j])*fac[j]*fac[m-j];if(integral<fac[m+1]*BigInt(mask&1)+fac[m]*BigInt((mask>>(N-1)&1)-(mask&1)))throw Error("integral");tests++}}
let results=[];
for(let prev of old.results){
let row=input.find(x=>x[0]===prev.r&&x[1]===prev.g),[r,g,q]=row,lit=row[7],den=BigInt(q)**BigInt(r),rank=new Map(),cache=new Map();
for(let [t,p]of Object.entries(lit)){let a=parse(t),W=w(a,r);rank.set(t,{a,t,w:W,W:W*labels(a,q),p:BigInt(p)*S/P})}
const get=(t,g)=>{let k=g+":"+t;if(!cache.has(k))cache.set(k,children(t,g));return cache.get(k)};
let saving=0n,details=[],start=states;
for(let a0 of prev.selectedDetails){let a=rank.get(a0.type),A=[...a.a,...Array(q-a.a.length).fill(0)],z=classes(A,get),lo=0n,base=0n;
let count=H=>[...H].reduce((s,[t,n])=>{let c=rank.get(t);return s+(c.w===a.w&&c.p>0n?n:0n)},0n),M=0n;
for(let i=0;i<z.groups.length;i++){let m=z.groups[i].m;M+=BigInt(m)*(count(z.single[i])+count(z.loop[i]));for(let j=0;j<=i;j++)if(z.pair[i][j])M+=(i===j?bin(m,2):BigInt(m*z.groups[j].m))*count(z.pair[i][j])}
const f=j=>c=>c.w<a.w?S-c.p:c.w===a.w?S-c.p*BigInt(j)/BigInt(D):S;
for(let j=0;j<D;j++){let v=evalFailure(z,rank,f(j),false);lo+=v;if(j%2===0)base+=v}
let baseline=a.p*(base/64n)/S;if(baseline!==BigInt(a0.newLower))throw Error("baseline mismatch "+r+" "+a.t+" "+baseline+" "+a0.newLower);
let endpoint0=evalFailure(z,rank,f(0),true),endpoint1=evalFailure(z,rank,f(D),false);
let correction=endpoint1>endpoint0?(endpoint1-endpoint0)/(BigInt(D)*(M+1n)):0n;
let fine=a.p*(lo/BigInt(D))/S,refined=a.p*(lo/BigInt(D)+correction)/S,delta=refined>baseline?a.W*(refined-baseline):0n;
saving+=delta;details.push({type:a.t,M:String(M),baseline:String(baseline),fine:String(fine),refined:String(refined),endpoint0:String(endpoint0),endpoint1:String(endpoint1),correction:String(correction),saving:String(delta)})}
let upper=BigInt(prev.upperNumerator)-saving;if(BigInt(prev.upperDenominator)!==den*S||upper<0n)throw Error("denominator");results.push({r,g,q,previous:prev.lower,lower:Number((den*S-upper)*P/(den*S)),upperNumerator:String(upper),upperDenominator:String(den*S),saving:String(saving),details,states:states-start})}
return {scale:String(S),bins:D,monotoneBooleanFunctions:tests,results};}
const fs=require("node:fs");
const full=fs.readFileSync(process.argv[2],"utf8"),prior=fs.readFileSync(process.argv[3],"utf8");
const input=JSON.parse(full.split("\n").find(x=>x.startsWith("const input=")).slice(12,-1));
const old=JSON.parse(prior.split("\x60\x60\x60json\n")[1].split("\n\x60\x60\x60")[0]);
console.log(JSON.stringify(replay(input,old),null,2));
```

## Executed receipt
```json
{
  "scale": "1000000000000000000000000000000",
  "bins": 128,
  "monotoneBooleanFunctions": 31,
  "results": [
    {
      "r": 14,
      "g": 2,
      "q": 48,
      "previous": 919058593,
      "lower": 919076530,
      "upperNumerator": "27890212157506540280293090187415399794890413900336288",
      "upperDenominator": "344649238497994142121984000000000000000000000000000000",
      "saving": "6181920178617082365401215094432811912397206528000",
      "details": [
        {
          "type": "2,1,1,1,1,1,1,1,1,1,1,1,1",
          "M": "45197",
          "baseline": "563975397438251653919851849",
          "fine": "593553008860348405830026840",
          "refined": "593554365137708165333942705",
          "endpoint0": "0",
          "endpoint1": "123779781892582565947881315066",
          "correction": "21395405682459429542630",
          "saving": "3233706094911163087401849891189326075596377292800"
        },
        {
          "type": "2,2,1,1,1,1,1,1,1,1,1,1",
          "M": "36767",
          "baseline": "66364810608582659413016614",
          "fine": "71672342463961375169575823",
          "refined": "71672650010012479186638102",
          "endpoint0": "0",
          "endpoint1": "19554901701981505570063221689",
          "correction": "4155044319700024811415",
          "saving": "531920520840259691092337382018297388472603443200"
        },
        {
          "type": "1,1,1,1,1,1,1,1,1,1,1,1,1,1",
          "M": "51527",
          "baseline": "1667510739114881878807669714",
          "fine": "1724831107090524265955963538",
          "refined": "1724833372675328096909177880",
          "endpoint0": "0",
          "endpoint1": "271935944910526849940999603054",
          "correction": "41230002515399220135927",
          "saving": "2410295661173463283772328049867296702338347008000"
        },
        {
          "type": "2,2,2,1,1,1,1,1,1,1,1",
          "M": "27155",
          "baseline": "1327370074235285952190245",
          "fine": "1474990232554029753666171",
          "refined": "1475002187702879325347643",
          "endpoint0": "0",
          "endpoint1": "473751622804796421577899537",
          "correction": "136293436189515099557",
          "saving": "5997901692196303134699771357891745989878784000"
        }
      ],
      "states": 308576
    },
    {
      "r": 20,
      "g": 2,
      "q": 88,
      "previous": 953125466,
      "lower": 953135204,
      "upperNumerator": "36349644951364309348169967441293567064051649668913028287134590898400",
      "upperDenominator": "775627936381895764407110123826159026176000000000000000000000000000000",
      "saving": "7552509795994607073211181491641864899947535038218532537958400000",
      "details": [
        {
          "type": "2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1",
          "M": "329292",
          "baseline": "34377229289195105315038304",
          "fine": "38196046194269890782142965",
          "refined": "38196071410374627239577958",
          "endpoint0": "0",
          "endpoint1": "25263970183865141584255317364",
          "correction": "599389501329959697372",
          "saving": "859498213777783505349186764918145920174978036545014069657600000"
        },
        {
          "type": "2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1",
          "M": "383865",
          "baseline": "269952169198926804711306226",
          "fine": "288750528962396863923187950",
          "refined": "288750631487494780323309788",
          "endpoint0": "0",
          "endpoint1": "133070083364686988344294403762",
          "correction": "2708262847677619524625",
          "saving": "3871437074299351631908693865197237474623070514311489880064000000"
        },
        {
          "type": "2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1",
          "M": "272387",
          "baseline": "752128263732876186374681",
          "fine": "885951166721810403913790",
          "refined": "885952301118818488441032",
          "endpoint0": "0",
          "endpoint1": "840617181380334629748738720",
          "correction": "24110172729833415183",
          "saving": "16968718501043887215158757708501127428425041224620998656000000"
        },
        {
          "type": "1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1",
          "M": "434180",
          "baseline": "818817212060993378846368169",
          "fine": "856316619706138979104819988",
          "refined": "856316796688564685910246433",
          "endpoint0": "0",
          "endpoint1": "287118000400770442430557755758",
          "correction": "5166300179259385098584",
          "saving": "2804605789416428048738142103817980377721061446137407589580800000"
        }
      ],
      "states": 622121
    }
  ]
}
```
