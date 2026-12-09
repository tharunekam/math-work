# Exact absent-child repair probability and selected quadrature refinement

Disjoint repeated-fibre lower strand. Root IN_PROGRESS. Dependencies: 303f1479b8ceecc65ff5c379c0625134c7621a64 (full partition), 2b9f962201a267dc0b695eb4bec3cd01e4a23769 (selected exact gap-two count). The preceding upper numerator is a pinned dependency; no full baseline replay, global optimum, literature priority, explicit large cover, exact closed case, or Lean verification claimed.

**All-rank absent-child identity.** Fix an absent central child A with priority y. Only parents for which A has minimum weight are eligible to choose it: if any child is initially selected the parent chooses a selected child, and if none is selected the parent chooses the minimum-weight child with minimum priority. For a competing child c in any eligible parent, its nonblocking probability is (1-p_c) if w_c>w_A, and (1-p_c)(1-y) if w_c=w_A. Lower-weight competitors cannot belong to eligible parents. The blocker indicators are independent conditional on A's absence and priority. Compress by positive excess u=(c-A)_+, as in the earlier selected-child formula, now with these different nonblocking factors. Conditional on every proper excess-class bit, the failure probability is exactly the product of (1-F_e) over **eligible** extensions e of total gap whose proper excess classes are all nonblocking. Integrate this expression over y to obtain the exact probability of non-retention conditional on absence. Ineligible parents contribute factor 1, not factor 0. This identity holds at all ranks and gaps, for arbitrary independent p and positive weights, even when some classes are empty. The conditional failure is nondecreasing in y by coupling other priorities.

For gap two, the preceding binomial count sum applies with ineligible loops or pairs omitted, so their failure factor is 1. Coordinates with identical multiplicities have identical class probabilities and eligibility, by permutation symmetry. Groups that meet no eligible parent may be dropped entirely. The same exact joint probability representation applies to both selected and absent branches. If both conditional failure integrals are evaluated, the expected missing weight of A is exactly w_A times [p_A(1-L_selected)+(1-p_A)(1-L_absent)], where L denotes each integrated failure probability. This is an equality for the specified random cover, not a determination of the optimal limiting density.

**Directed numerical test.** Keep the existing q,p. For the 12 largest absent masses, lower-bound the previous real interval-covariance upper repair contribution by downward V and mean factors and upward complementary product; this lies below the published directed upper repair contribution irrespective of the original multiplication order. Compare to a new upper contribution using the exact eligibility-restricted conditional failure and a 128-bin left sum. Subtract only positive certified differences. Separately, for the four largest positive-selection mass types (all in the previous 24 improved types), compare a 64-bin lower sum to an upward bound on the 32-bin sum, subtracting only positive differences in selected-retention saving. These corrections affect disjoint selected and absent branches, so are additive without double counting. A first 32-bin repair trial on 24 types per pair found no certified improvements; this replay uses finer integration and also tests selected refinements. All 3900 eligibility checks and 33024 Boolean configuration tests cover small labelled occupancies or every eligibility mask for q=2,3. The literal replay below parses dependencies as data, not code.

## Literal replay (Node.js)

```js
function replay(input,prior){
const S=10n**30n,P=10n**9n,ceil=(a,b)=>(a+b-1n)/b,fac=[1n];for(let i=1;i<=100;i++)fac.push(fac[i-1]*BigInt(i));
const bin=(n,k)=>fac[n]/fac[k]/fac[n-k],key=a=>a.filter(x=>x>0).sort((a,b)=>b-a).join(","),parse=t=>t?t.split(",").map(Number):[],add=(m,k,n=1n)=>m.set(k,(m.get(k)||0n)+n);
function* parts(n,max=n,a=[]){if(!n){yield a;return}for(let i=Math.min(n,max);i>=1;i--)yield*parts(n-i,i,[...a,i])}
function* comps(n,q,a=[]){if(q===1){yield [...a,n];return}for(let i=0;i<=n;i++)yield*comps(n-i,q-1,[...a,i])}
const hist=a=>{let m=new Map();for(let v of a)add(m,v);return [...m].map(([v,n])=>[v,Number(n)])},w=(a,r)=>fac[r]/a.reduce((x,v)=>x*fac[v],1n);
function labels(a,q){let v=fac[q]/fac[q-a.length];for(let [,m]of hist(a))v/=fac[m];return v}
function children(t,g){let a=parse(t),m=new Map();for(let i=0;i<a.length;i++){if(g===1||a[i]>=2){let b=a.slice();b[i]-=g;add(m,key(b))}if(g===2)for(let j=i+1;j<a.length;j++){let b=a.slice();b[i]--;b[j]--;add(m,key(b))}}return m}
function minus(h,...subs){let m=new Map(h);for(let sub of subs)for(let [t,n]of sub){let z=(m.get(t)||0n)-n;if(z<0n)throw Error("negative class");if(z)m.set(t,z);else m.delete(t)}return m}
const mul=(a,b,up)=>up?ceil(a*b,S):a*b/S;
function pow(a,n,up=false){let v=S;for(;n;n=Math.floor(n/2)){if(n%2)v=mul(v,a,up);if(n>=2)a=mul(a,a,up)}return v}
function classes(A,get,eligible){let central=new Map([[key(A),1n]]),groups=hist(A).map(([v,m])=>({v,m,idx:A.map((x,i)=>x===v?i:-1).filter(i=>i>=0)}));
const ext=(i,j)=>{let b=A.slice();b[i]++;if(j!==undefined)b[j]++;return key(b)};
const single=groups.map(g=>minus(get(ext(g.idx[0]),1),central)),loop=[],pair=groups.map(()=>[]),all=new Map();
for(let i=0;i<groups.length;i++){let g=groups[i],v=g.idx[0],t=ext(v,v),h=get(t,2);loop[i]=eligible(h)?minus(h,central,single[i]):null;if(loop[i])add(all,t,BigInt(g.m));for(let j=0;j<=i;j++){let h0=groups[j];if(i===j&&g.m<2){pair[i][j]=null;continue}let u=i===j?g.idx[1]:h0.idx[0],s=ext(v,u),h=get(s,2);pair[i][j]=eligible(h)?minus(h,central,single[i],single[j]):null;if(pair[i][j])add(all,s,i===j?bin(g.m,2):BigInt(g.m*h0.m))}}
return {groups,single,loop,pair,all};
}
let eligibilityChecks=0,booleanChecks=0;
for(let r=3;r<=7;r++)for(let q=2;q<=4;q++)for(let A of comps(r,q)){
let aW=w(A,r),z=classes(A,children,h=>[...h.keys()].every(t=>w(parse(t),r)>=aW)),direct=new Map();
for(let e of comps(2,q)){let b=A.map((v,i)=>v+e[i]),ok=true;for(let d of comps(2,q)){if(d.some((v,i)=>v>b[i]))continue;if(w(b.map((v,i)=>v-d[i]),r)<aW)ok=false}if(ok)add(direct,key(b));eligibilityChecks++}
if(direct.size!==z.all.size||[...direct].some(([t,n])=>z.all.get(t)!==n))throw Error("eligible histogram");
}
for(let q=2;q<=3;q++){let E=[];for(let i=0;i<q;i++)for(let j=0;j<=i;j++)E.push([i,j]);for(let mask=0;mask<2**E.length;mask++){let brute=0n,sum=0n;for(let T=0;T<2**q;T++){let n=0;for(let h=0;h<E.length;h++){let [i,j]=E[h];if((mask>>h&1)&&(T>>i&1)&&(T>>j&1))n++}sum+=2n**BigInt(E.length-n);for(let U=0;U<2**E.length;U++){let fail=true;for(let h=0;h<E.length;h++){let [i,j]=E[h];if((mask>>h&1)&&(T>>i&1)&&(T>>j&1)&&(U>>h&1)){fail=false;break}}if(fail)brute++;booleanChecks++}}if(sum!==brute)throw Error("conditional identity")}}
let states=0;
function evalFailure(z,rank,f,up){let {groups,single,loop,pair}=z;function prob(H,u){let v=S;for(let [t,n]of H){v=mul(v,pow(f(rank.get(t)),Number(n),u),u);if(!v)break}return v}
let order=groups.map((_,i)=>i).filter(i=>loop[i]||pair[i].some(x=>x)||pair.some((row,j)=>j>i&&row[i])).sort((i,j)=>groups[i].m-groups[j].m),local=[],cross=[];
for(let i of order){let m=groups[i].m,live=prob(single[i],up),dead=S-prob(single[i],!up),l=loop[i]?S-prob(loop[i],!up):S,pa=pair[i][i]?S-prob(pair[i][i],!up):S;local[i]=[];
for(let c=0;c<=m;c++){let v=bin(m,c)*mul(pow(live,c,up),pow(dead,m-c,up),up);v=mul(v,pow(l,c,up),up);v=mul(v,pow(pa,c*(c-1)/2,up),up);local[i][c]=v}
cross[i]=[];for(let h of order.filter(h=>h<i)){let v=pair[i][h]?S-prob(pair[i][h],!up):S,n=m*groups[h].m,arr=[S];for(let c=1;c<=n;c++)arr.push(mul(arr[c-1],v,up));cross[i][h]=arr}}
let counts=Array(groups.length).fill(0);
function sum(pos,weight){if(!weight)return 0n;if(pos===order.length){states++;return weight}let i=order[pos],out=0n;for(let c=0;c<local[i].length;c++){let z=mul(weight,local[i][c],up);if(!z)continue;for(let h=0;h<pos&&z;h++){let l=order[h];z=mul(z,cross[Math.max(i,l)][Math.min(i,l)][c*counts[l]],up)}counts[i]=c;out+=sum(pos+1,z)}return out}
let v=sum(0,S);if(!up&&v>S)throw Error("lower probability >1");return v>S?S:v;
}
const results=[];
for(let row of input.filter(x=>x[1]===2)){
let [r,g,q]=row,lit=row[7],old=prior.results.find(x=>x.r===r&&x.g===g),den=BigInt(q)**BigInt(r),rank=new Map(),cache=new Map();
for(let a of parts(r)){let t=key(a),W=w(a,r);rank.set(t,{a,t,w:W,W:W*labels(a,q),p:BigInt(lit[t])*S/P})}
if([...rank.values()].reduce((z,a)=>z+a.W,0n)!==den)throw Error("mass");
const get=(t,g)=>{let k=g+":"+t;if(!cache.has(k))cache.set(k,children(t,g));return cache.get(k)};
let types=[...rank.values()],repairTypes=types.filter(a=>a.p<S).sort((a,b)=>a.W*(S-a.p)>b.W*(S-b.p)?-1:a.W*(S-a.p)<b.W*(S-b.p)?1:a.t<b.t?-1:1).slice(0,12),selectedTypes=types.filter(a=>a.p>0n).sort((a,b)=>a.W>b.W?-1:a.W<b.W?1:a.t<b.t?-1:1).slice(0,4);
let repairSaving=0n,selectedSaving=0n,repairDetails=[],selectedDetails=[],startStates=states;
for(let a of repairTypes){
let A=[...a.a,...Array(q-a.a.length).fill(0)],z=classes(A,get,h=>[...h.keys()].every(t=>rank.get(t).w>=a.w));if(!z.all.size)continue;
let d0=Number(bin(a.a.filter(v=>v===1).length+2,2)),n=Math.min(d0,8),d=d0*4,lo=0,weighted=0n;
let parents=[...z.all].map(([t,M])=>{let H=get(t,2),B=0,V=S;for(let [s,N]of H){let c=rank.get(s);if(c.w===a.w)B+=Number(N);V=V*pow(S-c.p,Number(N-(s===a.t?1n:0n)))/S}return {M:Number(M),B,V}});
for(let j=n-1;j>=0;j--){let end=d-j*4,start=lo,step=(end-start)/4;for(let v=1;v<=4;v++){let hi=start+v*step,h=hi-lo,prod=S;for(let {M,B,V}of parents){let diff=pow(BigInt(hi)*S/BigInt(d),B)-pow(ceil(BigInt(lo)*S,BigInt(d)),B,true);if(diff<0n)diff=0n;let mean=BigInt(d)*diff/BigInt(B*h),chance=V*mean/S;prod=ceil(prod*pow(S-chance,M,true),S)}weighted+=BigInt(h)*(S-prod);lo=hi}}
let oldLower=(S-a.p)*(weighted/BigInt(d))/S,D=128,fail=0n;
for(let j=0;j<D;j++)fail+=evalFailure(z,rank,c=>c.w===a.w?(S-c.p)*BigInt(D-j)/BigInt(D):S-c.p,false);
let newUpper=ceil((S-a.p)*(S-fail/BigInt(D)),S),saving=oldLower>newUpper?a.W*(oldLower-newUpper):0n;repairSaving+=saving;repairDetails.push({type:a.t,oldLower:String(oldLower),newUpper:String(newUpper),saving:String(saving)});
}
for(let a of selectedTypes){
let A=[...a.a,...Array(q-a.a.length).fill(0)],z=classes(A,get,()=>true),D=64,lo=0n,hi=0n;
for(let j=0;j<D;j++){let f=c=>c.w<a.w?S-c.p:c.w===a.w?S-c.p*BigInt(j)/BigInt(D):S;lo+=evalFailure(z,rank,f,false);if(j%2===0)hi+=evalFailure(z,rank,f,true)}
let newLower=a.p*(lo/64n)/S,oldUpper=ceil(a.p*ceil(hi,32n),S),saving=newLower>oldUpper?a.W*(newLower-oldUpper):0n;selectedSaving+=saving;selectedDetails.push({type:a.t,oldUpper:String(oldUpper),newLower:String(newLower),saving:String(saving)});
}
let upper=BigInt(old.upperNumerator)-repairSaving-selectedSaving;if(BigInt(old.upperDenominator)!==den*S||upper<0n)throw Error("denominator");
results.push({r,g,q,previous:old.lower,lower:Number((den*S-upper)*P/(den*S)),upperNumerator:String(upper),upperDenominator:String(den*S),repairSaving:String(repairSaving),selectedSaving:String(selectedSaving),repairDetails,selectedDetails,states:states-startStates});
}
return {scale:String(S),repairBins:128,selectedBins:64,eligibilityChecks,booleanChecks,results}
}
const fs=require("node:fs");
const full=fs.readFileSync(process.argv[2],"utf8"),latest=fs.readFileSync(process.argv[3],"utf8");
const input=JSON.parse(full.split("\n").find(x=>x.startsWith("const input=")).slice(12,-1));
const prior=JSON.parse(latest.split("\x60\x60\x60json\n")[1].split("\n\x60\x60\x60")[0]);
console.log(JSON.stringify(replay(input,prior),null,2));
```

## Executed receipt

```json
{
  "scale": "1000000000000000000000000000000",
  "repairBins": 128,
  "selectedBins": 64,
  "eligibilityChecks": 3900,
  "booleanChecks": 33024,
  "results": [
    {
      "r": 14,
      "g": 2,
      "q": 48,
      "previous": 919023863,
      "lower": 919058593,
      "upperNumerator": "27896394077685157362658491402509832606802811106864288",
      "upperDenominator": "344649238497994142121984000000000000000000000000000000",
      "repairSaving": "0",
      "selectedSaving": "11969680840587407103913588354301798803317133209600",
      "repairDetails": [
        {
          "type": "2,1,1,1,1,1,1,1,1,1,1,1,1",
          "oldLower": "6134437236486266588421495351",
          "newUpper": "7923687497859993454961577410",
          "saving": "0"
        },
        {
          "type": "2,2,1,1,1,1,1,1,1,1,1,1",
          "oldLower": "8654727072235695598924230223",
          "newUpper": "10349010228978198711502415218",
          "saving": "0"
        },
        {
          "type": "1,1,1,1,1,1,1,1,1,1,1,1,1,1",
          "oldLower": "4528176481897821205746823360",
          "newUpper": "6377720719930456463347187902",
          "saving": "0"
        },
        {
          "type": "2,2,2,1,1,1,1,1,1,1,1",
          "oldLower": "12920594964257859580156393041",
          "newUpper": "14445986081006105495742724716",
          "saving": "0"
        },
        {
          "type": "3,2,1,1,1,1,1,1,1,1,1",
          "oldLower": "10555617471874261217733632730",
          "newUpper": "12165276801247086009737032057",
          "saving": "0"
        },
        {
          "type": "3,1,1,1,1,1,1,1,1,1,1,1",
          "oldLower": "7305871017884084788779929047",
          "newUpper": "9051165529561923981304018649",
          "saving": "0"
        },
        {
          "type": "3,2,2,1,1,1,1,1,1,1",
          "oldLower": "16309670920827392480293666049",
          "newUpper": "17662284568197971835895733203",
          "saving": "0"
        },
        {
          "type": "2,2,2,2,1,1,1,1,1,1",
          "oldLower": "21008869938269508207688784715",
          "newUpper": "22187939009858082000721558372",
          "saving": "0"
        },
        {
          "type": "3,2,2,2,1,1,1,1,1",
          "oldLower": "28119784227820002658138732631",
          "newUpper": "28896875359757473716740336939",
          "saving": "0"
        },
        {
          "type": "4,2,1,1,1,1,1,1,1,1",
          "oldLower": "13022926398294485303685557562",
          "newUpper": "14499527098691217203431484338",
          "saving": "0"
        },
        {
          "type": "4,1,1,1,1,1,1,1,1,1,1",
          "oldLower": "8767921228965418743302712628",
          "newUpper": "10443349739957707821673549918",
          "saving": "0"
        },
        {
          "type": "3,3,1,1,1,1,1,1,1,1",
          "oldLower": "13039272572731148081821935329",
          "newUpper": "14515912870306693680052692323",
          "saving": "0"
        }
      ],
      "selectedDetails": [
        {
          "type": "2,1,1,1,1,1,1,1,1,1,1,1,1",
          "oldUpper": "506967874982661649960829892",
          "newLower": "563975397438251653919851849",
          "saving": "6232319352504434587328953026498226814956716441600"
        },
        {
          "type": "2,2,1,1,1,1,1,1,1,1,1,1",
          "oldUpper": "56440781408866346759894514",
          "newLower": "66364810608582659413016614",
          "saving": "994527976736645577882108683296588505789245440000"
        },
        {
          "type": "1,1,1,1,1,1,1,1,1,1,1,1,1,1",
          "oldUpper": "1554971907046366139425780957",
          "newLower": "1667510739114881878807669714",
          "saving": "4732020177723338076947882793545686333908412416000"
        },
        {
          "type": "2,2,2,1,1,1,1,1,1,1,1",
          "oldUpper": "1061211110931659611038856",
          "newLower": "1327370074235285952190245",
          "saving": "10813333622988861754643850961297148662758912000"
        }
      ],
      "states": 299380
    },
    {
      "r": 20,
      "g": 2,
      "q": 88,
      "previous": 953106837,
      "lower": 953125466,
      "upperNumerator": "36357197461160303955243178622785208928951597203951246819672549298400",
      "upperDenominator": "775627936381895764407110123826159026176000000000000000000000000000000",
      "repairSaving": "0",
      "selectedSaving": "14449475363689146788200997269120731268353925407088872832204800000",
      "repairDetails": [
        {
          "type": "2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1",
          "oldLower": "4087810528426850719079722550",
          "newUpper": "6303964363067388290045378813",
          "saving": "0"
        },
        {
          "type": "2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1",
          "oldLower": "3250712206323850599022064526",
          "newUpper": "5528810066306121101670704630",
          "saving": "0"
        },
        {
          "type": "2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1",
          "oldLower": "5271253451599650675033321329",
          "newUpper": "7424936543168846240000548006",
          "saving": "0"
        },
        {
          "type": "1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1",
          "oldLower": "2637599228318799655580533502",
          "newUpper": "4979696274651323151862428350",
          "saving": "0"
        },
        {
          "type": "2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1",
          "oldLower": "7019723793375867787998514863",
          "newUpper": "9105282882685058998032304473",
          "saving": "0"
        },
        {
          "type": "3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1",
          "oldLower": "4644732340720184012605213867",
          "newUpper": "6831977931940225959586340674",
          "saving": "0"
        },
        {
          "type": "3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1",
          "oldLower": "6076318748849227816751078710",
          "newUpper": "8196715341377048555131584176",
          "saving": "0"
        },
        {
          "type": "3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1",
          "oldLower": "3652121590043815708095958678",
          "newUpper": "5903000027524300127852306421",
          "saving": "0"
        },
        {
          "type": "3,2,2,2,1,1,1,1,1,1,1,1,1,1,1",
          "oldLower": "8246815909525512550699578963",
          "newUpper": "10289629485105278050150510645",
          "saving": "0"
        },
        {
          "type": "2,2,2,2,2,1,1,1,1,1,1,1,1,1,1",
          "oldLower": "9756018117152186590519606767",
          "newUpper": "11757744696689147556192163885",
          "saving": "0"
        },
        {
          "type": "4,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1",
          "oldLower": "5306428521908573505401371097",
          "newUpper": "7460029693028367942419139382",
          "saving": "0"
        },
        {
          "type": "3,2,2,2,2,1,1,1,1,1,1,1,1,1",
          "oldLower": "11764160821472333888762569971",
          "newUpper": "13703199138430025665900464287",
          "saving": "0"
        }
      ],
      "selectedDetails": [
        {
          "type": "2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1",
          "oldUpper": "27403322364115257298464483",
          "newLower": "34377229289195105315038304",
          "saving": "1569601558523520363720682704514737317681480071769053345382400000"
        },
        {
          "type": "2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1",
          "oldUpper": "234117530085042738157852678",
          "newLower": "269952169198926804711306226",
          "saving": "7379941416484693609527933062779097791421395290368253689856000000"
        },
        {
          "type": "2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1",
          "oldUpper": "524893684460129462952868",
          "newLower": "752128263732876186374681",
          "saving": "28813056941797411312593663718893717842111766141110550528000000"
        },
        {
          "type": "1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1",
          "oldUpper": "745664434882000607389273572",
          "newLower": "818817212060993378846368169",
          "saving": "5471119331739135403639787838108002441408938278810455246438400000"
        }
      ],
      "states": 694974
    }
  ]
}
```
