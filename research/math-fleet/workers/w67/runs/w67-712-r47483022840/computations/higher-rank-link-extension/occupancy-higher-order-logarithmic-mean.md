# All-rank higher-order rational logarithmic means and midpoint integration

For a nonnegative log-concave term f on [l,u], its integral is at least (u-l)L(a,b), where a,b are endpoint values and L is the logarithmic mean. For a,b>0 put s=a+b, z=|a-b|/s and A=s/2. The geometric-series tail bound for atanh gives, for every integer m>=1,

    atanh(z)/z <= sum_{j=0}^{m-1} z^(2j)/(2j+1) + z^(2m)/((2m+1)(1-z²)).

The right side decreases with m: replacing the first geometric-tail coefficient by the next smaller one on the remaining tail can only decrease it. It tends to atanh(z)/z for z<1. Thus its reciprocal times A gives a monotone hierarchy of rational lower bounds on L. At z=0 take the continuous value A, and if either endpoint is zero use zero. The m=1 case is the preceding R; at m=2, with d=a-b and v=s²-d², the formula is

    R2(a,b)=15 s³ v / (2(15 s² v + 5 d² v + 3 d⁴)).

Even if the rational approximation is not proved monotone in each argument, the true logarithmic mean is, by its integral representation. Hence using directed lower endpoints in R2 is rigorous. This applies termwise to the exact proper-class conditioning sum for all k>r>2, including absent and selected children. Bisect each prior interval, take the sum of the two half-interval termwise bounds, and retain the maximum with the previous certified interval bound; this ensures monotonicity of the certificate even with rounding. The eight prior refined terms are reproduced exactly, no full baseline replay. Same selection probabilities and fibre counts. No absent-child numerical gain, exact closed case, optimality, or Lean verdict.

Input blobs (in CLI order): 03861eff2baa73e4eb662049bc66e309ff0bbfe5, 605ac875f129e9863634536e4cfb203a6d0f5c4b, 37dea16cc088a66ac083779bd9e99146c77ed168, 294a8c96dbcbe8a7bed3b59ead0ab5492ef36855.

## Literal replay (Node)

```js
function replay(input,old,adaptive){
const S=10n**30n,P=10n**9n,D=1024,fac=[1n];for(let i=1;i<=100;i++)fac.push(fac[i-1]*BigInt(i));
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
let states=0,pairs=0,midStates=0;
function evalTerms(z,rank,f){let {groups,single,loop,pair}=z;function prob(H,u){let v=S;for(let [t,n]of H){v=mul(v,pow(f(rank.get(t)),Number(n),u),u);if(!v)break}return v}
let order=groups.map((_,i)=>i).sort((i,j)=>groups[i].m-groups[j].m),local=[],cross=[];
for(let i of order){let m=groups[i].m,live=prob(single[i],false),dead=S-prob(single[i],true),l=S-prob(loop[i],true),pa=pair[i][i]?S-prob(pair[i][i],true):S;local[i]=[];
for(let c=0;c<=m;c++){let v=bin(m,c)*mul(pow(live,c),pow(dead,m-c),false);v=mul(v,pow(l,c),false);v=mul(v,pow(pa,c*(c-1)/2),false);local[i][c]=v}
cross[i]=[];for(let h of order.filter(h=>h<i)){let v=S-prob(pair[i][h],true),n=m*groups[h].m,arr=[S];for(let c=1;c<=n;c++)arr.push(mul(arr[c-1],v,false));cross[i][h]=arr}}
let counts=Array(groups.length).fill(0),terms=new Map();
function sum(pos,weight,index){if(!weight)return 0n;if(pos===order.length){states++;terms.set(index,weight);return weight}let i=order[pos],out=0n;for(let c=0;c<local[i].length;c++){let v=mul(weight,local[i][c],false);if(!v)continue;for(let h=0;h<pos&&v;h++){let l=order[h];v=mul(v,cross[Math.max(i,l)][Math.min(i,l)][c*counts[l]],false)}counts[i]=c;out+=sum(pos+1,v,index*local[i].length+c)}return out}
let total=sum(0,S,0);if(total>S)throw Error("lower probability >1");return {total,terms};}
function mean(a,b){if(!a||!b)return 0n;return 6n*a*b*(a+b)/(a*a+10n*a*b+b*b)}
function mean2(a,b){if(!a||!b)return 0n;let s=a+b,d=a-b,s2=s*s,d2=d*d,v=s2-d2;return 15n*s*s2*v/(2n*(15n*s2*v+5n*d2*v+3n*d2*d2))}
let results=[];
for(let prev of old.results){let row=input.find(x=>x[0]===prev.r&&x[1]===prev.g),[r,g,q]=row,lit=row[7],den=BigInt(q)**BigInt(r),rank=new Map(),cache=new Map();for(let [t,p]of Object.entries(lit)){let a=parse(t),W=w(a,r);rank.set(t,{a,t,w:W,W:W*labels(a,q),p:BigInt(p)*S/P})}const get=(t,g)=>{let k=g+":"+t;if(!cache.has(k))cache.set(k,children(t,g));return cache.get(k)};
let saving=0n,details=[],start=states,startPairs=pairs;
for(let a0 of prev.details){let a=rank.get(a0.type),A=[...a.a,...Array(q-a.a.length).fill(0)],z=classes(A,get),B=BigInt(adaptive.results.find(x=>x.r===r).details.find(x=>x.type===a0.type).witnessBound);const f=j=>c=>{if(c.w===a.w&&(c.p*BigInt(2*j))%(2n*BigInt(D)))throw Error("nonexact priority");return c.w<a.w?S-c.p:c.w===a.w?S-c.p*BigInt(2*j)/(2n*BigInt(D)):S};let vals=new Map();const val=j=>{if(!vals.has(j))vals.set(j,evalTerms(z,rank,f(j)));return vals.get(j).total};
let mesh=Array.from({length:257},(_,i)=>4*i);mesh.forEach(val);
let choose=Array.from({length:256},(_,i)=>i).sort((i,j)=>{let x=val(4*i+4)-val(4*i),y=val(4*j+4)-val(4*j);return x>y?-1:x<y?1:i-j}).slice(0,64);mesh.push(...choose.map(i=>4*i+2));mesh.sort((a,b)=>a-b);mesh.forEach(val);
let intervals=mesh.slice(0,-1).map((l,i)=>({l,u:mesh[i+1]}));intervals.sort((a,b)=>{let x=BigInt(a.u-a.l)*(val(a.u)-val(a.l)),y=BigInt(b.u-b.l)*(val(b.u)-val(b.l));return x>y?-1:x<y?1:a.l-b.l});mesh.push(...intervals.slice(0,64).map(x=>(x.l+x.u)/2));mesh.sort((a,b)=>a-b);mesh.forEach(val);
let n=0n,newN=0n,newN2=0n,improved=0,midImproved=0;for(let i=0;i+1<mesh.length;i++){let l=mesh[i],u=mesh[i+1],width=BigInt(u-l),witness=B*val(l)+val(u);n+=width*witness;let termSum=0n;for(let [k,x]of vals.get(l).terms){let y=vals.get(u).terms.get(k);if(y){pairs++;termSum+=mean(x,y)}}let alt=termSum*(B+1n);if(alt>witness)improved++;newN+=width*(alt>witness?alt:witness);let mid=(l+u)/2,st=states,mt=evalTerms(z,rank,f(mid));midStates+=states-st;let split=0n;for(let [k,m]of mt.terms){let x=vals.get(l).terms.get(k)||0n,y=vals.get(u).terms.get(k)||0n;split+=mean2(x,m)+mean2(m,y)}let best=2n*(alt>witness?alt:witness),candidate=split*(B+1n);if(candidate>best)midImproved++;newN2+=width*(candidate>best?candidate:best)}
let baseline=a.p*(n/(BigInt(D)*(B+1n)))/S;if(String(baseline)!==a0.refined)throw Error("baseline mismatch "+r+" "+a.t+" "+baseline+" "+a0.refined);let prior=a.p*(newN/(BigInt(D)*(B+1n)))/S,refined=a.p*(newN2/(2n*BigInt(D)*(B+1n)))/S,delta=a.W*(refined-baseline);saving+=delta;details.push({type:a.t,baseline:String(baseline),prior:String(prior),refined:String(refined),saving:String(delta),improvedIntervals:improved,midImproved})}
let upper=BigInt(prev.upperNumerator)-saving;if(BigInt(prev.upperDenominator)!==den*S||upper<0n)throw Error("denominator");results.push({r,g,q,previous:prev.lower,lower:Number((den*S-upper)*P/(den*S)),upperNumerator:String(upper),upperDenominator:String(den*S),saving:String(saving),details,states:states-start,pairedTerms:pairs-startPairs})}
return {scale:String(S),midStates,results};}

function verify(result,prior){for(let row of result.results){let before=prior.results.find(x=>x.r===row.r);for(let t of row.details){if(t.prior!==before.details.find(x=>x.type===t.type).refined)throw Error("prior mismatch "+t.type)}if(row.lower<=before.lower)throw Error("not strictly improved");row.previous=before.lower;row.additionalSaving=String(BigInt(before.upperNumerator)-BigInt(row.upperNumerator))}return result;}
const fs=require("node:fs");
const input=JSON.parse(fs.readFileSync(process.argv[2],"utf8").split("\n").find(x=>x.startsWith("const input=")).slice(12,-1));
const receipt=p=>JSON.parse(fs.readFileSync(p,"utf8").split("\x60\x60\x60json\n")[1].split("\n\x60\x60\x60")[0]);
console.log(JSON.stringify(verify(replay(input,receipt(process.argv[3]),receipt(process.argv[4])),receipt(process.argv[5])),null,2));
```

## Executed receipt

```json
{
  "scale": "1000000000000000000000000000000",
  "midStates": 3799355,
  "results": [
    {
      "r": 14,
      "g": 2,
      "q": 48,
      "previous": 919094841,
      "lower": 919094845,
      "upperNumerator": "27883899987535346222903477871311827938411891048393888",
      "upperDenominator": "344649238497994142121984000000000000000000000000000000",
      "saving": "1074013629173552550922163085125231414597493043200",
      "details": [
        {
          "type": "2,1,1,1,1,1,1,1,1,1,1,1,1",
          "baseline": "619101655576235198997756810",
          "prior": "623840665226561955666114022",
          "refined": "623844615702158357284907553",
          "saving": "518521782874800772414504676837713742774345318400",
          "improvedIntervals": 349,
          "midImproved": 349
        },
        {
          "type": "2,2,1,1,1,1,1,1,1,1,1,1",
          "baseline": "76445414887848740225493270",
          "prior": "77210243097184496793458209",
          "refined": "77210634926657853009097032",
          "saving": "76685862328671821477081983528002155769598156800",
          "improvedIntervals": 343,
          "midImproved": 343
        },
        {
          "type": "1,1,1,1,1,1,1,1,1,1,1,1,1,1",
          "baseline": "1771479372632148571887567952",
          "prior": "1782830599047553473355973525",
          "refined": "1782846370185630005187799177",
          "saving": "477958237121727894888060568979973571326412800000",
          "improvedIntervals": 353,
          "midImproved": 352
        },
        {
          "type": "2,2,2,1,1,1,1,1,1,1,1",
          "baseline": "1611538755088709450706836",
          "prior": "1632397982632706346690434",
          "refined": "1632405162264162397305907",
          "saving": "847746848352062142515855779541944727136768000",
          "improvedIntervals": 336,
          "midImproved": 336
        }
      ],
      "states": 2208779,
      "pairedTerms": 1101420,
      "additionalSaving": "1134585385076881422714149013802467606727680000"
    },
    {
      "r": 20,
      "g": 2,
      "q": 88,
      "previous": 953145220,
      "lower": 953145222,
      "upperNumerator": "36341874543545158936356088778044982713247306511225488542863845298400",
      "upperDenominator": "775627936381895764407110123826159026176000000000000000000000000000000",
      "saving": "1148863297750565095261838569539341437600442571386101245542400000",
      "details": [
        {
          "type": "2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1",
          "baseline": "41706974383850937449494957",
          "prior": "42236266053546806643490003",
          "refined": "42236642026311478121789025",
          "saving": "119211105917652409624904637175246603373523951500829553459200000",
          "improvedIntervals": 275,
          "midImproved": 264
        },
        {
          "type": "2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1",
          "baseline": "305411680577877517692785250",
          "prior": "308131694916835751432878901",
          "refined": "308134434335861745504834309",
          "saving": "560735749607475532948291350542372146734754980315380072448000000",
          "improvedIntervals": 286,
          "midImproved": 275
        },
        {
          "type": "2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1",
          "baseline": "1014275769902096329310903",
          "prior": "1033522752593442316009161",
          "refined": "1033533122661146426461214",
          "saving": "2441807947411009203500100212552691401742216074888380416000000",
          "improvedIntervals": 263,
          "midImproved": 253
        },
        {
          "type": "1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1",
          "baseline": "888190352572514454299859166",
          "prior": "894417945833770572852967275",
          "refined": "894427451950521519215053652",
          "saving": "466474634278026143485142481609169996090421423495003239219200000",
          "improvedIntervals": 295,
          "midImproved": 286
        }
      ],
      "states": 5397899,
      "pairedTerms": 2690254,
      "additionalSaving": "1361067601083954770593499806555022679414888539418506035200000"
    }
  ]
}
```
