# All-rank adaptive priority mesh with exact directed savings

Disjoint W67 lower strand; root IN_PROGRESS. Let F be the conditional failure probability in either selected or absent branch of the random weighted occupancy cover. Let H=min(number of tied blockers, number of eligible parent clauses), as in the preceding parent-witness theorem. For any partition 0=y_0<...<y_n=1, integrate F(y_i+t(y_{i+1}-y_i)) >= F(y_i)+t^H(F(y_{i+1})-F(y_i)). Thus the integral is at least

sum_i (y_{i+1}-y_i) [ F(y_i)+(F(y_{i+1})-F(y_i))/(H+1) ].

In particular the left sum plus h_min*(F(1)-F(0))/(H+1) is valid. This remains true for a deterministic mesh chosen from exact or approximate probability evaluations: the inequality holds for every partition, not just meshes fixed before computation. Compare to any earlier certified lower integral and take the larger; no subtraction of unverified savings. On dyadic grids the tied-blocker probabilities here are exactly representable at scale 10^30. For each of the eight previously refined occupancy types evaluate the 256 baseline grid, reproduce its exact corrected integral term and endpoints, then bisect only the 64 intervals with greatest observed endpoint increments (ties by lower index). Use 1/512 in the endpoint correction. The total missing-weight numerator is the previous pinned certificate minus certified additional savings. This evaluates 320 rather than 512 distinct left endpoints per type, plus the two endpoints. No numerical optimization of q,p, no global optimum, exact root solution, Lean verdict or literature-priority claim. The full prior numerator is reused, not independently replayed.

Input blob 03861eff2baa73e4eb662049bc66e309ff0bbfe5; prior parent-witness source blob f0b5a098c98b86b76d6c64258feda27a401a778c.

## Literal replay (Node.js)
```js
function replay(input,old){
const S=10n**30n,P=10n**9n,D=512,fac=[1n];for(let i=1;i<=100;i++)fac.push(fac[i-1]*BigInt(i));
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
let M=BigInt(a0.M),B=BigInt(q*(q+1)/2);if(B>M)B=M;if(String(B)!==a0.witnessBound)throw Error('witness bound mismatch');
const f=j=>c=>c.w<a.w?S-c.p:c.w===a.w?S-c.p*BigInt(j)/BigInt(D):S;
let vals=[];for(let j=0;j<D;j+=2){let v=evalFailure(z,rank,f(j),false);vals.push(v);base+=v}
let endpoint0=evalFailure(z,rank,f(0),true),endpoint1=evalFailure(z,rank,f(D),false);
let diff=endpoint1>endpoint0?endpoint1-endpoint0:0n;
let oldcorr=diff/(256n*(B+1n)),baseline=a.p*(base/256n+oldcorr)/S;
if(baseline!==BigInt(a0.refined)||String(endpoint0)!==a0.endpoint0||String(endpoint1)!==a0.endpoint1)throw Error("baseline mismatch "+r+" "+a.t);
vals.push(endpoint1);let order=Array.from({length:256},(_,i)=>i).sort((i,j)=>{let x=vals[i+1]-vals[i],y=vals[j+1]-vals[j];return x>y?-1:x<y?1:i-j}).slice(0,64);lo=2n*base;for(let i of order){let mid=evalFailure(z,rank,f(2*i+1),false);lo+=mid-vals[i]}let correction=diff/(BigInt(D)*(B+1n)),refined=a.p*(lo/BigInt(D)+correction)/S;if(refined<baseline)refined=baseline;let delta=a.W*(refined-baseline);
saving+=delta;details.push({type:a.t,M:String(M),witnessBound:String(B),baseline:String(baseline),refined:String(refined),endpoint0:String(endpoint0),endpoint1:String(endpoint1),correction:String(correction),saving:String(delta)})}
let upper=BigInt(prev.upperNumerator)-saving;if(BigInt(prev.upperDenominator)!==den*S||upper<0n)throw Error("denominator");results.push({r,g,q,previous:prev.lower,lower:Number((den*S-upper)*P/(den*S)),upperNumerator:String(upper),upperDenominator:String(den*S),saving:String(saving),details,states:states-start})}
return {scale:String(S),baseBins:256,extraMidpointsPerType:64,clauseWitnessTests:tests,results};}

function adaptiveRegression(){
let checks=0;const pop=x=>x.toString(2).replace(/0/g,"").length;
for(let cs=1;cs<128;cs++){
 let clauses=[];for(let c=1;c<8;c++)if(cs>>(c-1)&1)clauses.push(c);
 const F=x=>clauses.every(c=>c&x);
 // integral numerator at denominator 12: k!(3-k)!/4!
 let exact=0;for(let x=0;x<8;x++)if(F(x))exact+=pop(x)===0||pop(x)===3?3:1;
 const v=j=>{let n=0;for(let x=0;x<8;x++)if(F(x))n+=j**pop(x)*(8-j)**(3-pop(x));return n};
 let H=Math.min(3,clauses.length);
 for(let mesh of [[0,1,2,4,8],[0,2,3,6,8],[0,1,4,7,8]]){
 let num=0;for(let i=0;i<mesh.length-1;i++){let l=mesh[i],u=mesh[i+1];num+=(u-l)*((H+1)*v(l)+v(u)-v(l))}
 if(num*12>exact*8*512*(H+1))throw Error("adaptive regression");checks++;
 }
}
return checks;
}

const fs=require("node:fs");
const full=fs.readFileSync(process.argv[2],"utf8"),prior=fs.readFileSync(process.argv[3],"utf8");
const input=JSON.parse(full.split("\n").find(x=>x.startsWith("const input=")).slice(12,-1));
const old=JSON.parse(prior.split("\x60\x60\x60json\n")[1].split("\n\x60\x60\x60")[0]);
let v=replay(input,old);v.adaptiveExactTests=adaptiveRegression();console.log(JSON.stringify(v,null,2));
```

## Executed receipt
```json
{
  "scale": "1000000000000000000000000000000",
  "baseBins": 256,
  "extraMidpointsPerType": 64,
  "clauseWitnessTests": 1177,
  "results": [
    {
      "r": 14,
      "g": 2,
      "q": 48,
      "previous": 919085656,
      "lower": 919090075,
      "upperNumerator": "27885543818228600577186357608092383178306788486499488",
      "upperDenominator": "344649238497994142121984000000000000000000000000000000",
      "saving": "1523180310205116395738703559923088506968726937600",
      "details": [
        {
          "type": "2,1,1,1,1,1,1,1,1,1,1,1,1",
          "M": "45197",
          "witnessBound": "1176",
          "baseline": "608636110507600435330250075",
          "refined": "616111432872977103597668649",
          "endpoint0": "0",
          "endpoint1": "123779781892582565947881315066",
          "correction": "205401347926041057023751",
          "saving": "817235940752199509427846285087684354154013491200"
        },
        {
          "type": "2,2,1,1,1,1,1,1,1,1,1,1",
          "M": "36767",
          "witnessBound": "1176",
          "baseline": "74417483430102074954153000",
          "refined": "75804140153948361394006471",
          "endpoint0": "0",
          "endpoint1": "19554901701981505570063221689",
          "correction": "32449589963196795298665",
          "saving": "138962600597198430581426546560900027179594854400"
        },
        {
          "type": "1,1,1,1,1,1,1,1,1,1,1,1,1,1",
          "M": "51527",
          "witnessBound": "1176",
          "baseline": "1753803448220403237036146926",
          "refined": "1767249399528568209835281673",
          "endpoint0": "0",
          "endpoint1": "271935944910526849940999603054",
          "correction": "451253094650274217324566",
          "saving": "565373851224839060425728344888813337624385536000"
        },
        {
          "type": "2,2,2,1,1,1,1,1,1,1,1",
          "M": "27155",
          "witnessBound": "1176",
          "baseline": "1552609731771466644078459",
          "refined": "1592186952324677684132416",
          "endpoint0": "0",
          "endpoint1": "473751622804796421577899537",
          "correction": "786147950969089219111",
          "saving": "1607917630879395303702383385690788010733056000"
        }
      ],
      "states": 857971
    },
    {
      "r": 20,
      "g": 2,
      "q": 88,
      "previous": 953140180,
      "lower": 953142681,
      "upperNumerator": "36343845261880849031666245959258536041417820736930378867922200498400",
      "upperDenominator": "775627936381895764407110123826159026176000000000000000000000000000000",
      "saving": "1939570087691637201735940800445118634803387729826409699737600000",
      "details": [
        {
          "type": "2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1",
          "M": "329292",
          "witnessBound": "3916",
          "baseline": "40189713219269554964825370",
          "refined": "41206276264737411796153292",
          "endpoint0": "0",
          "endpoint1": "25263970183865141584255317364",
          "correction": "12597317274792342266211",
          "saving": "228795560027565969417134019632927590158439381999143611596800000"
        },
        {
          "type": "2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1",
          "M": "383865",
          "witnessBound": "3916",
          "baseline": "298374675079029229877597286",
          "refined": "303232588958788661496966263",
          "endpoint0": "0",
          "endpoint1": "133070083364686988344294403762",
          "correction": "66352439768101678353318",
          "saving": "1000459910451896287042031365642518516434771249611638226944000000"
        },
        {
          "type": "2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1",
          "M": "272387",
          "witnessBound": "3916",
          "baseline": "958056129495450147498358",
          "refined": "995364109261670370471778",
          "endpoint0": "0",
          "endpoint1": "840617181380334629748738720",
          "correction": "419155075921232084178",
          "saving": "4730604597363115471345193470291700242227905441403371520000000"
        },
        {
          "type": "1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1",
          "M": "434180",
          "witnessBound": "3916",
          "baseline": "875306619479694752824022223",
          "refined": "884740782203296628310833542",
          "endpoint0": "0",
          "endpoint1": "287118000400770442430557755758",
          "correction": "143165010092610357511407",
          "saving": "705584012614811829805430221699380827967949192774224489676800000"
        }
      ],
      "states": 1960681
    }
  ],
  "adaptiveExactTests": 381
}
```
