# Termwise log-concave integration for the all-rank repeated-fibre lower construction

For fixed central child A and priority y, each competitor nonblocking probability is constant or a nonnegative affine function 1-p y (selected case) or (1-p)(1-y) (absent case). Each excess-class nonblocking probability G is a product of such factors; G is log-concave (sum of logs of affine factors) and convex (differentiate the product twice; every pair of decreasing affine factors contributes a nonnegative product). Thus 1-G is nonnegative concave, hence log-concave. Condition on proper excess classes as in the exact all-rank conditional formula. The summand for each proper-class pattern is its independent pattern probability times the product of maximal-class blocking probabilities for parents not already blocked. Each summand is a product of G or 1-G and is log-concave, including identically zero cases. In gap two symmetry groups identical summands into count states, with constant positive binomial multiplicity, preserving log-concavity. The sum need not be log-concave: apply the inequality termwise.

For a nonnegative log-concave summand f on [l,u], with endpoint values a,b, integral f >= (u-l) L(a,b) where L is the logarithmic mean (integral of a^(1-t)b^t, zero if either endpoint is zero). A useful entirely rational lower bound is

L(a,b) >= R(a,b) = 6ab(a+b)/(a²+10ab+b²),

with R=0 if ab=0. Indeed for a,b>0 put z=|a-b|/(a+b), A=(a+b)/2. L=A z/atanh(z), with continuous value at z=0. The series atanh(z)/z = 1+sum_{j>=1}z^(2j)/(2j+1) <= 1+z²/(3(1-z²)) gives R. R is increasing separately in both arguments: it is the reciprocal of (1/6)(1/a+1/b+8/(a+b)), so lower endpoint values can be substituted. All operations in the replay use directed integer floors. For each interval take the maximum of this termwise lower integral and the prior parent-witness lower integral; neither is subtracted from the other. Same 384-interval meshes, q,p and eight selected types. The previous total numerator is pinned, but all eight previous refined terms are reproduced exactly. No absent-child savings, exact root, global optimality, literature priority, or Lean verdict.

Input blobs: 03861eff2baa73e4eb662049bc66e309ff0bbfe5, 605ac875f129e9863634536e4cfb203a6d0f5c4b, 37dea16cc088a66ac083779bd9e99146c77ed168. Executed replay:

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
for(let a0 of prev.details){let a=rank.get(a0.type),A=[...a.a,...Array(q-a.a.length).fill(0)],z=classes(A,get),B=BigInt(adaptive.results.find(x=>x.r===r).details.find(x=>x.type===a0.type).witnessBound);const f=j=>c=>{if(c.w===a.w&&(c.p*BigInt(j))%BigInt(D))throw Error("nonexact priority");return c.w<a.w?S-c.p:c.w===a.w?S-c.p*BigInt(j)/BigInt(D):S};let vals=new Map();const val=j=>{if(!vals.has(j))vals.set(j,evalTerms(z,rank,f(j)));return vals.get(j).total};
let mesh=Array.from({length:257},(_,i)=>4*i);mesh.forEach(val);
let choose=Array.from({length:256},(_,i)=>i).sort((i,j)=>{let x=val(4*i+4)-val(4*i),y=val(4*j+4)-val(4*j);return x>y?-1:x<y?1:i-j}).slice(0,64);mesh.push(...choose.map(i=>4*i+2));mesh.sort((a,b)=>a-b);mesh.forEach(val);
let intervals=mesh.slice(0,-1).map((l,i)=>({l,u:mesh[i+1]}));intervals.sort((a,b)=>{let x=BigInt(a.u-a.l)*(val(a.u)-val(a.l)),y=BigInt(b.u-b.l)*(val(b.u)-val(b.l));return x>y?-1:x<y?1:a.l-b.l});mesh.push(...intervals.slice(0,64).map(x=>(x.l+x.u)/2));mesh.sort((a,b)=>a-b);mesh.forEach(val);
let n=0n,newN=0n,improved=0;for(let i=0;i+1<mesh.length;i++){let l=mesh[i],u=mesh[i+1],width=BigInt(u-l),witness=B*val(l)+val(u);n+=width*witness;let termSum=0n;for(let [k,x]of vals.get(l).terms){let y=vals.get(u).terms.get(k);if(y){pairs++;termSum+=mean(x,y)}}let alt=termSum*(B+1n);if(alt>witness)improved++;newN+=width*(alt>witness?alt:witness)}
let baseline=a.p*(n/(BigInt(D)*(B+1n)))/S;if(String(baseline)!==a0.refined)throw Error("baseline mismatch "+r+" "+a.t+" "+baseline+" "+a0.refined);let refined=a.p*(newN/(BigInt(D)*(B+1n)))/S,delta=a.W*(refined-baseline);saving+=delta;details.push({type:a.t,baseline:String(baseline),refined:String(refined),saving:String(delta),improvedIntervals:improved})}
let upper=BigInt(prev.upperNumerator)-saving;if(BigInt(prev.upperDenominator)!==den*S||upper<0n)throw Error("denominator");results.push({r,g,q,previous:prev.lower,lower:Number((den*S-upper)*P/(den*S)),upperNumerator:String(upper),upperDenominator:String(den*S),saving:String(saving),details,states:states-start,pairedTerms:pairs-startPairs})}
return {scale:String(S),results};}
const fs=require("node:fs");
const input=JSON.parse(fs.readFileSync(process.argv[2],"utf8").split("\n").find(x=>x.startsWith("const input=")).slice(12,-1));
const receipt=p=>JSON.parse(fs.readFileSync(p,"utf8").split("\x60\x60\x60json\n")[1].split("\n\x60\x60\x60")[0]);
console.log(JSON.stringify(replay(input,receipt(process.argv[3]),receipt(process.argv[4])),null,2));
```

## Executed receipt

```json
{
  "scale": "1000000000000000000000000000000",
  "results": [
    {
      "r": 14,
      "g": 2,
      "q": 48,
      "previous": 919091728,
      "lower": 919094841,
      "upperNumerator": "27883901122120731299784900585460841740879497776073888",
      "upperDenominator": "344649238497994142121984000000000000000000000000000000",
      "saving": "1072879043788475669499448936111428946990765363200",
      "details": [
        {
          "type": "2,1,1,1,1,1,1,1,1,1,1,1,1",
          "baseline": "619101655576235198997756810",
          "refined": "623840665226561955666114022",
          "saving": "518089899073321234958511164764491196661528985600",
          "improvedIntervals": 349
        },
        {
          "type": "2,2,1,1,1,1,1,1,1,1,1,1",
          "baseline": "76445414887848740225493270",
          "refined": "77210243097184496793458209",
          "saving": "76646595477927984284035666548575729503977369600",
          "improvedIntervals": 343
        },
        {
          "type": "1,1,1,1,1,1,1,1,1,1,1,1,1,1",
          "baseline": "1771479372632148571887567952",
          "refined": "1782830599047553473355973525",
          "saving": "477295094078281578267930428354805232021530624000",
          "improvedIntervals": 353
        },
        {
          "type": "2,2,2,1,1,1,1,1,1,1,1",
          "baseline": "1611538755088709450706836",
          "refined": "1632397982632706346690434",
          "saving": "847455158944871988971676443556788803728384000",
          "improvedIntervals": 336
        }
      ],
      "states": 1105337,
      "pairedTerms": 1101420
    },
    {
      "r": 20,
      "g": 2,
      "q": 88,
      "previous": 953143741,
      "lower": 953145220,
      "upperNumerator": "36341875904612760020310859371544789268269985926114027961369880498400",
      "upperDenominator": "775627936381895764407110123826159026176000000000000000000000000000000",
      "saving": "1147502230149481140491245069732786414921027682846682739507200000",
      "details": [
        {
          "type": "2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1",
          "baseline": "41706974383850937449494957",
          "refined": "42236266053546806643490003",
          "saving": "119126486572466068124090715836085438962205090179928082022400000",
          "improvedIntervals": 275
        },
        {
          "type": "2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1",
          "baseline": "305411680577877517692785250",
          "refined": "308131694916835751432878901",
          "saving": "560171581740100335443596487604059103117941832966144540672000000",
          "improvedIntervals": 286
        },
        {
          "type": "2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1",
          "baseline": "1014275769902096329310903",
          "refined": "1033522752593442316009161",
          "saving": "2440493035956048860456862427775904602118861350138216448000000",
          "improvedIntervals": 263
        },
        {
          "type": "1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1",
          "baseline": "888190352572514454299859166",
          "refined": "894417945833770572852967275",
          "saving": "465763668800958688063101003864865968238761898350471900364800000",
          "improvedIntervals": 295
        }
      ],
      "states": 2701986,
      "pairedTerms": 2690254
    }
  ]
}
```
