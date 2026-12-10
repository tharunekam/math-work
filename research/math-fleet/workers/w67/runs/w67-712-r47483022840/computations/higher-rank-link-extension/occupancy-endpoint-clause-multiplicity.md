# Endpoint-conditioned clause multiplicity and directed local priority quadrature

Disjoint W67 lower strand, Erdos712 root IN_PROGRESS. Let F(y) be the failure probability for the central child: the Boolean CNF of eligible parents, each clause consisting of competing children that block that parent. Couple tied competitor priorities by independent uniforms. Condition on all non-switching coordinates and on endpoint blocking sets X_l=x, X_u=z (x subset z). In a transition F(x)=0,F(z)=1, the switched coordinates W=z\\x independently enter at l+t(u-l) with probability t, because their independent uniform marks conditioned to lie in (l,u] remain independent uniforms on that interval. For each unmet clause C at x, set D_C=C intersect W, nonempty since F(z)=1. Drop duplicate sets and supersets of another D_C (the CNF is unchanged). If the resulting distinct inclusion-minimal sets are D_1,...,D_h, Harris gives the conditional bound

P(F(l+t(u-l))=1 | x,z) >= product_i [1-(1-t)^|D_i|].

The right side is at least t^h. Its integral on t in [0,1] is exactly sum_{J subset [h]} (-1)^|J|/(1+sum_{j in J}|D_j|), by expansion and integration. Averaging over endpoint states, including the constant zero and one cases, gives an all-rank integral lower bound with the actual endpoint clause sizes, not a worst-case exponent. It also dominates the earlier single-witness bound in the sense that the exact transition probability is >= both: the product itself need not dominate t^min(M,B) if there are more clauses than switching variables, so take max of the two certified bounds before integration, or max of their integrated bounds. No new numerical credit is taken for the clause-multiplicity inequality itself. Exhaustive small CNF regression checks follow.

For numerical progress use the previous nonuniform interval theorem on each individual interval, evaluating (H F(l)+F(u))/(H+1) with both endpoint values rounded down. This avoids subtraction of a lower bound from a lower bound and credits the actual interval length instead of using the minimum mesh width. Reproduce the previous eight exact adaptive terms (including endpoint correction), then bisect 64 further intervals chosen by width times endpoint increment; selection affects efficiency only, not validity. Same q,p and 10^30 directed arithmetic. The whole previous missing-weight numerator remains a pinned dependency. No complete root proof, global optimum, literature priority or Lean verdict.

Input Git blob 03861eff2baa73e4eb662049bc66e309ff0bbfe5; previous adaptive certificate blob 37dea16cc088a66ac083779bd9e99146c77ed168.

## Literal executable replay (Node.js)
```js
function replay(input,old){
const S=10n**30n,P=10n**9n,D=1024,fac=[1n];for(let i=1;i<=100;i++)fac.push(fac[i-1]*BigInt(i));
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
let results=[];
for(let prev of old.results){
let row=input.find(x=>x[0]===prev.r&&x[1]===prev.g),[r,g,q]=row,lit=row[7],den=BigInt(q)**BigInt(r),rank=new Map(),cache=new Map();
for(let [t,p]of Object.entries(lit)){let a=parse(t),W=w(a,r);rank.set(t,{a,t,w:W,W:W*labels(a,q),p:BigInt(p)*S/P})}
const get=(t,g)=>{let k=g+":"+t;if(!cache.has(k))cache.set(k,children(t,g));return cache.get(k)};
let saving=0n,details=[],start=states;
for(let a0 of prev.details){let a=rank.get(a0.type),A=[...a.a,...Array(q-a.a.length).fill(0)],z=classes(A,get);
let B=BigInt(a0.witnessBound);
const f=j=>c=>{if(c.w===a.w&&(c.p*BigInt(j))%BigInt(D))throw Error("nonexact priority");return c.w<a.w?S-c.p:c.w===a.w?S-c.p*BigInt(j)/BigInt(D):S};
let vals=new Map();const val=j=>{if(!vals.has(j))vals.set(j,evalFailure(z,rank,f(j),false));return vals.get(j)};
let oldmesh=Array.from({length:257},(_,i)=>4*i);oldmesh.forEach(val);
let endpoint0=evalFailure(z,rank,f(0),true),endpoint1=val(D);
if(String(endpoint0)!==a0.endpoint0||String(endpoint1)!==a0.endpoint1)throw Error("endpoint mismatch");
let choose=Array.from({length:256},(_,i)=>i).sort((i,j)=>{let x=val(4*i+4)-val(4*i),y=val(4*j+4)-val(4*j);return x>y?-1:x<y?1:i-j}).slice(0,64);
oldmesh.push(...choose.map(i=>4*i+2));oldmesh.sort((a,b)=>a-b);oldmesh.forEach(val);
function left(mesh){let n=0n;for(let i=0;i+1<mesh.length;i++)n+=BigInt(mesh[i+1]-mesh[i])*val(mesh[i]);return n/BigInt(D)}
let diff=endpoint1>endpoint0?endpoint1-endpoint0:0n;
let baseline=a.p*(left(oldmesh)+diff/(512n*(B+1n)))/S;
if(String(baseline)!==a0.refined)throw Error("baseline mismatch "+r+" "+a.t+" "+baseline+" "+a0.refined);
let intervals=oldmesh.slice(0,-1).map((l,i)=>({l,u:oldmesh[i+1]}));intervals.sort((a,b)=>{let x=BigInt(a.u-a.l)*(val(a.u)-val(a.l)),y=BigInt(b.u-b.l)*(val(b.u)-val(b.l));return x>y?-1:x<y?1:a.l-b.l});
let mesh=[...oldmesh,...intervals.slice(0,64).map(x=>(x.l+x.u)/2)].sort((a,b)=>a-b);mesh.forEach(val);
let n=0n;for(let i=0;i+1<mesh.length;i++){let l=mesh[i],u=mesh[i+1];n+=BigInt(u-l)*(B*val(l)+val(u))}
let refined=a.p*(n/(BigInt(D)*(B+1n)))/S;if(refined<baseline)refined=baseline;
let delta=a.W*(refined-baseline);saving+=delta;details.push({type:a.t,baseline:String(baseline),refined:String(refined),saving:String(delta),meshIntervals:mesh.length-1})}
let upper=BigInt(prev.upperNumerator)-saving;if(BigInt(prev.upperDenominator)!==den*S||upper<0n)throw Error("denominator");results.push({r,g,q,previous:prev.lower,lower:Number((den*S-upper)*P/(den*S)),upperNumerator:String(upper),upperDenominator:String(den*S),saving:String(saving),details,states:states-start})}
return {scale:String(S),extraMidpointsPerType:64,results};}

function regression(){
const pop=x=>x.toString(2).replace(/0/g,"").length;let checks=0,strict=0,transitions=0;
for(let cs=1;cs<128;cs++){let clauses=[];for(let c=1;c<8;c++)if(cs>>(c-1)&1)clauses.push(c);let F=x=>clauses.every(c=>c&x);
for(let x=0;x<8;x++)for(let y=0;y<8;y++)if((x&y)===x&&!F(x)&&F(y)){
let sw=y&~x,n=pop(sw),ds=[...new Set(clauses.filter(c=>!(c&x)).map(c=>c&sw))];ds=ds.filter(d=>!ds.some(e=>e!==d&&(d&e)===e));if(!ds.length||ds.some(d=>!d))throw Error("invalid clause");
transitions++;
for(let a of [1n,2n,3n]){let b=4n,num=0n;
for(let z=0;z<8;z++)if((z&sw)===z&&F(x|z))num+=a**BigInt(pop(z))*(b-a)**BigInt(n-pop(z));
let p=1n,e=0;for(let d of ds){let m=pop(d);e+=m;p*=b**BigInt(m)-(b-a)**BigInt(m)}
if(num*b**BigInt(e)<p*b**BigInt(n))throw Error("Harris endpoint");
let H=Math.min(n,clauses.length);if(num*b**BigInt(H)>a**BigInt(H)*b**BigInt(n))strict++;checks++;
}}}
return {transitions,checks,exactStrictOverWitness:strict};}

const fs=require("node:fs");
const input=JSON.parse(fs.readFileSync(process.argv[2],"utf8").split("\n").find(x=>x.startsWith("const input=")).slice(12,-1));
const old=JSON.parse(fs.readFileSync(process.argv[3],"utf8").split("\x60\x60\x60json\n")[1].split("\n\x60\x60\x60")[0]);
const result=replay(input,old);result.endpointRegression=regression();console.log(JSON.stringify(result,null,2));
```

## Executed receipt
```json
{
  "scale": "1000000000000000000000000000000",
  "extraMidpointsPerType": 64,
  "results": [
    {
      "r": 14,
      "g": 2,
      "q": 48,
      "previous": 919090075,
      "lower": 919091728,
      "upperNumerator": "27884974001164519775454400034396953169826488541437088",
      "upperDenominator": "344649238497994142121984000000000000000000000000000000",
      "saving": "569817064080801731957573695430008480299945062400",
      "details": [
        {
          "type": "2,1,1,1,1,1,1,1,1,1,1,1,1",
          "baseline": "616111432872977103597668649",
          "refined": "619101655576235198997756810",
          "saving": "326904626250533626076012989081866014705308876800",
          "meshIntervals": 384
        },
        {
          "type": "2,2,1,1,1,1,1,1,1,1,1,1",
          "baseline": "75804140153948361394006471",
          "refined": "76445414887848740225493270",
          "saving": "64264791125010560220738566182360429313099673600",
          "meshIntervals": 384
        },
        {
          "type": "1,1,1,1,1,1,1,1,1,1,1,1,1,1",
          "baseline": "1767249399528568209835281673",
          "refined": "1771479372632148571887567952",
          "saving": "177861434221949070072354004340056695153457152000",
          "meshIntervals": 384
        },
        {
          "type": "2,2,2,1,1,1,1,1,1,1,1",
          "baseline": "1592186952324677684132416",
          "refined": "1611538755088709450706836",
          "saving": "786212483308475588468135825725341128079360000",
          "meshIntervals": 384
        }
      ],
      "states": 1105337
    },
    {
      "r": 20,
      "g": 2,
      "q": 88,
      "previous": 953142681,
      "lower": 953143741,
      "upperNumerator": "36343023406842909501451350616614522054684906953796874644109387698400",
      "upperDenominator": "775627936381895764407110123826159026176000000000000000000000000000000",
      "saving": "821855037939530214895342644013986732913783133504223812812800000",
      "details": [
        {
          "type": "2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1",
          "baseline": "41206276264737411796153292",
          "refined": "41706974383850937449494957",
          "saving": "112691000403821270230482056999959660541170763620137701376000000",
          "meshIntervals": 384
        },
        {
          "type": "2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1",
          "baseline": "303232588958788661496966263",
          "refined": "305411680577877517692785250",
          "saving": "448771604450113269940968671352879541106385025354545905664000000",
          "meshIntervals": 384
        },
        {
          "type": "2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1",
          "baseline": "995364109261670370471778",
          "refined": "1014275769902096329310903",
          "saving": "2397974624462865438230419238894888713779070359023616000000000",
          "meshIntervals": 384
        },
        {
          "type": "1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1",
          "baseline": "884740782203296628310833542",
          "refined": "888190352572514454299859166",
          "saving": "257994458461132809285661496422252642552448274170516589772800000",
          "meshIntervals": 384
        }
      ],
      "states": 2701986
    }
  ],
  "endpointRegression": {
    "transitions": 1177,
    "checks": 3531,
    "exactStrictOverWitness": 1224
  }
}
```
