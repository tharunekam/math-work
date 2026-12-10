# All-rank parent-witness endpoint refinement

Disjoint W67 lower construction; root IN_PROGRESS. The conditional failure event of the selected/absent child is a conjunction, over its eligible parents, of the event that at least one competitor blocks that parent. Fix all initial selections, fixed blockers, and the classification of each tied priority below, inside, or above a priority interval [l,u]. On the event that failure occurs at u but not at l, select for every parent not blocked at l one switching blocker which blocks it at u. Their union has size at most the number B of eligible parents, regardless of how many possible tied competitors there are. The selected priorities are conditionally independent uniforms within the interval (choose the witness by deterministic labels, not priority order). At relative time t all of these switches occur with probability t^size >= t^B. Therefore F(l+t(u-l)) >= F(l)+t^B(F(u)-F(l)). Integrating and summing D equal intervals gives the same endpoint correction as the preceding Bernstein theorem but with B=min(number of possible tied blockers, number of eligible parents). For gap g and q fibres, B is at most binom(q+g-1,g). This is valid for all k>r>2, arbitrary weights, and both conditional branches.

For gap two replay the eight previously refined selected types, exactly reproduce their 128-bin corrected values, then use 256 bins and B=min(M,q(q+1)/2). The preceding whole missing-weight upper numerator is a pinned dependency; subtract only the new certified savings. No exact limiting-density solution, global optimum, literature priority, or Lean verdict claimed.

Dependencies: full-partition input blob 03861eff2baa73e4eb662049bc66e309ff0bbfe5; prior Bernstein certificate blob cca3c6c35c0964a1edb7fa7bff47a99e52a133a1.

## Literal replay (Node.js)
```js
function replay(input,old){
const S=10n**30n,P=10n**9n,D=256,fac=[1n];for(let i=1;i<=100;i++)fac.push(fac[i-1]*BigInt(i));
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
// Every nonempty collection of nonempty clauses on three bits.
// For each endpoint transition x subset y, construct a switching witness.
for(let cs=1;cs<128;cs++){let clauses=[];for(let c=1;c<8;c++)if(cs>>(c-1)&1)clauses.push(c);const F=x=>clauses.every(c=>c&x);for(let x=0;x<8;x++)for(let y=0;y<8;y++)if((x&y)===x&&!F(x)&&F(y)){let z=0;for(let c of clauses)if(!(c&x)){let bits=c&y&~x;z|=bits&-bits}let n=z.toString(2).replace(/0/g,"").length;if(!F(x|z)||n>clauses.length)throw Error("witness");tests++}}
let results=[];
for(let prev of old.results){
let row=input.find(x=>x[0]===prev.r&&x[1]===prev.g),[r,g,q]=row,lit=row[7],den=BigInt(q)**BigInt(r),rank=new Map(),cache=new Map();
for(let [t,p]of Object.entries(lit)){let a=parse(t),W=w(a,r);rank.set(t,{a,t,w:W,W:W*labels(a,q),p:BigInt(p)*S/P})}
const get=(t,g)=>{let k=g+":"+t;if(!cache.has(k))cache.set(k,children(t,g));return cache.get(k)};
let saving=0n,details=[],start=states;
for(let a0 of prev.details){let a=rank.get(a0.type),A=[...a.a,...Array(q-a.a.length).fill(0)],z=classes(A,get),lo=0n,base=0n;
let M=BigInt(a0.M),B=BigInt(q*(q+1)/2);if(B>M)B=M;
const f=j=>c=>c.w<a.w?S-c.p:c.w===a.w?S-c.p*BigInt(j)/BigInt(D):S;
for(let j=0;j<D;j++){let v=evalFailure(z,rank,f(j),false);lo+=v;if(j%2===0)base+=v}
let endpoint0=evalFailure(z,rank,f(0),true),endpoint1=evalFailure(z,rank,f(D),false);
let diff=endpoint1>endpoint0?endpoint1-endpoint0:0n;
let oldcorr=diff/(128n*(M+1n)),baseline=a.p*(base/128n+oldcorr)/S;
if(baseline!==BigInt(a0.refined)||String(endpoint0)!==a0.endpoint0||String(endpoint1)!==a0.endpoint1)throw Error("baseline mismatch "+r+" "+a.t);
let correction=diff/(BigInt(D)*(B+1n)),refined=a.p*(lo/BigInt(D)+correction)/S,delta=refined>baseline?a.W*(refined-baseline):0n;
saving+=delta;details.push({type:a.t,M:String(M),witnessBound:String(B),baseline:String(baseline),refined:String(refined),endpoint0:String(endpoint0),endpoint1:String(endpoint1),correction:String(correction),saving:String(delta)})}
let upper=BigInt(prev.upperNumerator)-saving;if(BigInt(prev.upperDenominator)!==den*S||upper<0n)throw Error("denominator");results.push({r,g,q,previous:prev.lower,lower:Number((den*S-upper)*P/(den*S)),upperNumerator:String(upper),upperDenominator:String(den*S),saving:String(saving),details,states:states-start})}
return {scale:String(S),bins:D,clauseWitnessTests:tests,results};}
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
  "bins": 256,
  "clauseWitnessTests": 1177,
  "results": [
    {
      "r": 14,
      "g": 2,
      "q": 48,
      "previous": 919076530,
      "lower": 919085656,
      "upperNumerator": "27887066998538805693582096311652306266813757213437088",
      "upperDenominator": "344649238497994142121984000000000000000000000000000000",
      "saving": "3145158967734586710993875763093528076656686899200",
      "details": [
        {
          "type": "2,1,1,1,1,1,1,1,1,1,1,1,1",
          "M": "45197",
          "witnessBound": "1176",
          "baseline": "593554365137708165333942705",
          "refined": "608636110507600435330250075",
          "endpoint0": "0",
          "endpoint1": "123779781892582565947881315066",
          "correction": "410802695852082114047503",
          "saving": "1648804394394566841287783713825107024225325056000"
        },
        {
          "type": "2,2,1,1,1,1,1,1,1,1,1,1",
          "M": "36767",
          "witnessBound": "1176",
          "baseline": "71672650010012479186638102",
          "refined": "74417483430102074954153000",
          "endpoint0": "0",
          "endpoint1": "19554901701981505570063221689",
          "correction": "64899179926393590597331",
          "saving": "275071099935786868583614423818068436095055667200"
        },
        {
          "type": "1,1,1,1,1,1,1,1,1,1,1,1,1,1",
          "M": "51527",
          "witnessBound": "1176",
          "baseline": "1724833372675328096909177880",
          "refined": "1753803448220403237036146926",
          "endpoint0": "0",
          "endpoint1": "271935944910526849940999603054",
          "correction": "902506189300548434649133",
          "saving": "1218130484471385699014132781275342873325416448000"
        },
        {
          "type": "2,2,2,1,1,1,1,1,1,1,1",
          "M": "27155",
          "witnessBound": "1176",
          "baseline": "1475002187702879325347643",
          "refined": "1552609731771466644078459",
          "endpoint0": "0",
          "endpoint1": "473751622804796421577899537",
          "correction": "1572295901938178438223",
          "saving": "3152988932847302108344844175009743010889728000"
        }
      ],
      "states": 615245
    },
    {
      "r": 20,
      "g": 2,
      "q": 88,
      "previous": 953135204,
      "lower": 953140180,
      "upperNumerator": "36345784831968540668867981900058981160052624124660205277621938098400",
      "upperDenominator": "775627936381895764407110123826159026176000000000000000000000000000000",
      "saving": "3860119395768679301985541234585903999025544252823009512652800000",
      "details": [
        {
          "type": "2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1",
          "M": "329292",
          "witnessBound": "3916",
          "baseline": "38196071410374627239577958",
          "refined": "40189713219269554964825370",
          "endpoint0": "0",
          "endpoint1": "25263970183865141584255317364",
          "correction": "25194634549584684532422",
          "saving": "448704481432880714549680594777149771562859122098557160652800000"
        },
        {
          "type": "2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1",
          "M": "383865",
          "witnessBound": "3916",
          "baseline": "288750631487494780323309788",
          "refined": "298374675079029229877597286",
          "endpoint0": "0",
          "endpoint1": "133070083364686988344294403762",
          "correction": "132704879536203356706637",
          "saving": "1982017390198879450343355059915489017369990997508232544256000000"
        },
        {
          "type": "2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1",
          "M": "272387",
          "witnessBound": "3916",
          "baseline": "885952301118818488441032",
          "refined": "958056129495450147498358",
          "endpoint0": "0",
          "endpoint1": "840617181380334629748738720",
          "correction": "838310151842464168357",
          "saving": "9142674144870537411931946246906088648655530083747168256000000"
        },
        {
          "type": "1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1",
          "M": "434180",
          "witnessBound": "3916",
          "baseline": "856316796688564685910246433",
          "refined": "875306619479694752824022223",
          "endpoint0": "0",
          "endpoint1": "287118000400770442430557755758",
          "correction": "286330020185220715022814",
          "saving": "1420254849992048599680573633646359121444038603132472639488000000"
        }
      ],
      "states": 1238696
    }
  ]
}
```
