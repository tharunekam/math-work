# Exact conditional group elimination and 128-bin gap-two refinement

Disjoint W67 lower strand; root IN_PROGRESS. For any rank and deletion gap, after conditioning on proper excess classes the failure probability is the expectation of a product of parent factors, each depending only on the proper-class bits below that parent extension. Partition the relevant proper-class variables into components by linking any two that occur in a common nonconstant parent factor. Independence implies the expectation is the product of the component expectations (constant factors multiply separately); isolated variables that occur in no factor sum to one. More generally any variable group can be eliminated by summing its incident factors against its independent law conditional on remaining variables. This is exact finite variable elimination, not an optimal density formula.

For gap two use multiplicity-group counts c_i, group sizes m_i, independent singleton live probabilities a_i, loop blocking factors l_i and pair blocking factors b_ij. The count-state sum has local coefficient A_i(c)=binom(m_i,c) a_i^c (1-a_i)^(m_i-c) l_i^c b_ii^binom(c,2), and cross factors b_ij^(c_i c_j). Conditional on all other counts, eliminate group i exactly by evaluating the nonnegative polynomial sum_c A_i(c) z^c at z=product_(j != i) b_ij^c_j. Horner evaluation replaces repeated cross products by one polynomial evaluation; if b_ii=1 the expression simplifies to (1-a_i+a_i*l_i*z)^m_i. Zero probabilities and empty classes are allowed, with the convention x^0=1. The directed arithmetic below rounds all Horner inputs and products downward, and uses upward nonblocking products before complementing. Thus the 128-bin left sum is a certified lower bound on selected failure. The prior 64-bin values are independently reproduced using the original non-Horner recursion at the even endpoints; only eight unrefined types per pair are considered. Credit only positive increments over previously credited max(0,L64-U), preserving all other existing savings. The preceding entire numerator is pinned rather than independently recomputed. The all-rank factorization and gap-two elimination are mathematical identities; no Lean verdict, exact limiting density or global optimum claimed.

Inputs: full partition blob 03861eff2baa73e4eb662049bc66e309ff0bbfe5 and widened certificate blob 5c291571dad7564ffe058880ae42c9167b064d98. Extract the code and pass these immutable Markdown files in that order. The Horner regression tests the exact integer polynomial and binomial closed form. 

```js
function replay(input,old){
 const S=10n**30n,P=10n**9n,D=128,ceil=(a,b)=>(a+b-1n)/b;
 const fac=[1n];for(let i=1;i<=100;i++)fac.push(fac[i-1]*BigInt(i));
 const bin=(n,k)=>fac[n]/fac[k]/fac[n-k],key=a=>a.filter(x=>x>0).sort((a,b)=>b-a).join(","),parse=t=>t?t.split(",").map(Number):[],add=(m,k,n=1n)=>m.set(k,(m.get(k)||0n)+n);
 function* parts(n,max=n,a=[]){if(!n){yield a;return}for(let i=Math.min(n,max);i>=1;i--)yield*parts(n-i,i,[...a,i])}
 function hist(a){const m=new Map();for(let v of a)add(m,v);return [...m].map(([v,n])=>[v,Number(n)])}
 const w=(a,r)=>fac[r]/a.reduce((x,v)=>x*fac[v],1n);
 function labels(a,q){let v=fac[q]/fac[q-a.length];for(let [,m]of hist(a))v/=fac[m];return v}
 function children(t,g){const a=parse(t),m=new Map();for(let i=0;i<a.length;i++){if(g===1||a[i]>=2){const b=a.slice();b[i]-=g;add(m,key(b))}if(g===2)for(let j=i+1;j<a.length;j++){const b=a.slice();b[i]--;b[j]--;add(m,key(b))}}return m}
 function minus(h,...subs){let m=new Map(h);for(let sub of subs)for(let [t,n] of sub){const z=(m.get(t)||0n)-n;if(z<0n)throw Error("negative class");if(z)m.set(t,z);else m.delete(t)}return m}
 function pow(a,n,up=false){let v=S;const mul=(x,y)=>up?ceil(x*y,S):x*y/S;for(;n;n=Math.floor(n/2)){if(n%2)v=mul(v,a);if(n>=2)a=mul(a,a)}return v}
 function classes(A,get){let t=key(A),central=new Map([[t,1n]]),groups=hist(A).map(([v,m])=>({v,m,indices:A.map((x,i)=>x===v?i:-1).filter(i=>i>=0)}));
 const extend=(i,j)=>{const b=A.slice();b[i]++;if(j!==undefined)b[j]++;return key(b)};
 const singles=groups.map(g=>minus(get(extend(g.indices[0]),1),central)),loops=[],pairs=groups.map(()=>[]);
 for(let i=0;i<groups.length;i++){let g=groups[i],v=g.indices[0];loops[i]=minus(get(extend(v,v),2),central,singles[i]);for(let j=0;j<=i;j++){let h=groups[j];if(i===j&&g.m<2){pairs[i][j]=new Map();continue}let u=i===j?g.indices[1]:h.indices[0];pairs[i][j]=minus(get(extend(v,u),2),central,singles[i],singles[j])}}
 return {groups,singles,loops,pairs}}
 // Independent exact rational Horner regression; integer numerator with common denominator.
 let checks=0;
 for(let m=0;m<=8;m++)for(let a=0;a<=3;a++)for(let b=0;b<=3;b++)for(let z=0;z<=4;z++){
 const v=Array.from({length:m+1},(_,c)=>bin(m,c)*BigInt(a)**BigInt(c)*BigInt(b)**BigInt(m-c));
 let brute=v.reduce((s,x,c)=>s+x*BigInt(z)**BigInt(c)*5n**BigInt(m-c),0n),h=0n,scale=1n;
 for(let c=m;c>=0;c--){h=h*BigInt(z)+v[c]*scale;scale*=5n}
 if(h!==brute||h!==(5n*BigInt(b)+BigInt(a*z))**BigInt(m))throw Error("Horner regression");checks++
 }
 const results=[];
 for(let row of input.filter(x=>x[1]===2)){
 const [r,g,q]=row,lit=row[7],previous=old.results.find(x=>x.r===r&&x.g===g),den=BigInt(q)**BigInt(r),rank=new Map(),cache=new Map();
 for(let a of parts(r)){if(a.length>q)continue;let t=key(a),W=w(a,r);rank.set(t,{a,t,w:W,W:W*labels(a,q),p:BigInt(lit[t])*S/P})}
 if([...rank.values()].reduce((v,a)=>v+a.W,0n)!==den)throw Error("mass");
 const get=(t,g)=>{let k=g+":"+t;if(!cache.has(k))cache.set(k,children(t,g));return cache.get(k)};
 let extra=0n,states=0,hornerTerms=0,details=[];
 for(let prev of previous.details.filter(t=>!t.skip).slice(0,8)){
 const a=rank.get(prev.type),A=[...a.a,...Array(q-a.a.length).fill(0)],{groups,singles,loops,pairs}=classes(A,get);
 let newSum=0n,baseSum=0n;
 for(let j=0;j<D;j++){
 const f=c=>c.w<a.w?S-c.p:c.w===a.w?S-c.p*BigInt(j)/BigInt(D):S;
 function prob(H,up){let v=S;for(let [t,n]of H){let z=pow(f(rank.get(t)),Number(n),up);v=up?ceil(v*z,S):v*z/S;if(!v)break}return v}
 const order=groups.map((_,i)=>i).sort((i,j)=>groups[i].m-groups[j].m),local=[],cross=[],crossBase=[];
 for(let i=0;i<groups.length;i++){let m=groups[i].m,live=prob(singles[i],false),dead=S-prob(singles[i],true),loop=S-prob(loops[i],true),pair=S-prob(pairs[i][i],true);local[i]=[];
 for(let c=0;c<=m;c++){let z=bin(m,c)*(pow(live,c)*pow(dead,m-c)/S);z=z*pow(loop,c)/S;z=z*pow(pair,c*(c-1)/2)/S;local[i][c]=z}
 cross[i]=[];crossBase[i]=[];for(let h=0;h<i;h++){let v=S-prob(pairs[i][h],true),n=m*groups[h].m,arr=[S];crossBase[i][h]=v;for(let c=1;c<=n;c++)arr.push(arr[c-1]*v/S);cross[i][h]=arr}
 }
 const counts=Array(groups.length).fill(0);
 function sum(pos,weight,horner){if(!weight)return 0n;if(pos===order.length){states++;return weight}let i=order[pos],out=0n;
 if(horner&&pos===order.length-1){let z=S;for(let h=0;h<pos;h++){let l=order[h];z=z*pow(crossBase[Math.max(i,l)][Math.min(i,l)],counts[l])/S}for(let c=local[i].length-1;c>=0;c--){out=out*z/S+local[i][c];hornerTerms++}states++;return weight*out/S}
 for(let c=0;c<local[i].length;c++){let z=weight*local[i][c]/S;if(!z)continue;for(let h=0;h<pos&&z;h++){let l=order[h];z=z*cross[Math.max(i,l)][Math.min(i,l)][c*counts[l]]/S}counts[i]=c;out+=sum(pos+1,z,horner)}return out}
 const v=sum(0,S,true);if(v>S)throw Error("probability >1");newSum+=v;
 if(j%2===0)baseSum+=sum(0,S,false);
 }
 const L64=a.p*(baseSum/64n)/S,L128=a.p*(newSum/128n)/S,U=BigInt(prev.U);
 if(L64!==BigInt(prev.L64))throw Error("prior L64 mismatch "+r+" "+a.t);
 const before=L64>U?L64-U:0n,after=L128>U?L128-U:0n,gain=after>before?a.W*(after-before):0n;extra+=gain;
 details.push({type:a.t,L64:String(L64),L128:String(L128),gain:String(gain)});
 }
 const upper=BigInt(previous.upperNumerator)-extra;if(BigInt(previous.upperDenominator)!==den*S||upper<0n)throw Error("denominator");
 results.push({r,g,q,previous:previous.lower,lower:Number((den*S-upper)*P/(den*S)),upperNumerator:String(upper),upperDenominator:String(den*S),additionalSavingNumerator:String(extra),states,hornerTerms,details})
 }
 return {scale:String(S),priorityBins:D,hornerRegressionChecks:checks,results}
}
const fs=require('node:fs');
const docs=process.argv.slice(2).map(p=>fs.readFileSync(p,'utf8'));
const input=JSON.parse(docs[0].split('\n').find(x=>x.startsWith('const input=')).slice(12,-1));
const old=JSON.parse(docs[1].split('\x60\x60\x60json\n')[1].split('\n\x60\x60\x60')[0]);
console.log(JSON.stringify(replay(input,old),null,2));
```

## Executed receipt

```json
{
  "scale": "1000000000000000000000000000000",
  "priorityBins": 128,
  "hornerRegressionChecks": 720,
  "results": [
    {
      "r": 14,
      "g": 2,
      "q": 48,
      "previous": 919096376,
      "lower": 919097173,
      "upperNumerator": "27883097393258920069726020469273321186373757736710048",
      "upperDenominator": "344649238497994142121984000000000000000000000000000000",
      "additionalSavingNumerator": "274778694995666178612838998913195507120160409600",
      "states": 344587,
      "hornerTerms": 1389824,
      "details": [
        {
          "type": "3,2,1,1,1,1,1,1,1,1,1",
          "L64": "30330126540909981256125635",
          "L128": "32898261746904299638674368",
          "gain": "46371791297903544144628665606883516581033984000"
        },
        {
          "type": "3,1,1,1,1,1,1,1,1,1,1,1",
          "L64": "319953798003253724000702983",
          "L128": "337158659952793398674255013",
          "gain": "208990341131080320530282454202388921700151296000"
        },
        {
          "type": "3,2,2,1,1,1,1,1,1,1",
          "L64": "391210780517431786267582",
          "L128": "436927136583828029431359",
          "gain": "391017777723867146321429094455415949510656000"
        },
        {
          "type": "2,2,2,2,1,1,1,1,1,1",
          "L64": "2686226063225619820542",
          "L128": "3043540559397965819848",
          "gain": "2674136583284374143780203727253161948672000"
        },
        {
          "type": "3,2,2,2,1,1,1,1,1",
          "L64": "369790448850078046693",
          "L128": "420754617778853557462",
          "gain": "78238997328926950654344616892180514816000"
        },
        {
          "type": "4,2,1,1,1,1,1,1,1,1",
          "L64": "21058128202137349056222337",
          "L128": "22937821681454275738085912",
          "gain": "2009657019735669371759245357956071426707200000"
        },
        {
          "type": "4,1,1,1,1,1,1,1,1,1,1",
          "L64": "324716687805563569599645509",
          "L128": "343043169921887400137537543",
          "gain": "16545698254891850478715388039490153175381401600"
        },
        {
          "type": "3,3,1,1,1,1,1,1,1,1",
          "L64": "7669806127988588879495191",
          "L128": "8325618438052641684658777",
          "gain": "467437138750313640037382063677282944912384000"
        }
      ]
    },
    {
      "r": 20,
      "g": 2,
      "q": 88,
      "previous": 953145999,
      "lower": 953146389,
      "upperNumerator": "36340969318078673529051769156764131703342394537548541229812082610400",
      "upperDenominator": "775627936381895764407110123826159026176000000000000000000000000000000",
      "additionalSavingNumerator": "302787452598533449453861418375526640609499490228461423616000000",
      "states": 729727,
      "hornerTerms": 5364352,
      "details": [
        {
          "type": "2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1",
          "L64": "1021797376505271958480",
          "L128": "1289605785452733776583",
          "gain": "10729711155214193476640652847200595918678622583192576000000"
        },
        {
          "type": "3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1",
          "L64": "18801100377456515267241657",
          "L128": "21007264353275767983413525",
          "gain": "74597013021126454470070455282798663504852569626358631628800000"
        },
        {
          "type": "3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1",
          "L64": "269273295496947593227062",
          "L128": "320491083511138281710415",
          "gain": "1262790408345341910515179491403956194457651907706658816000000"
        },
        {
          "type": "3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1",
          "L64": "177773968607044569277650773",
          "L128": "190449094809762866815471828",
          "gain": "223746052428684614305531300692865500075336370440553709568000000"
        },
        {
          "type": "3,2,2,2,1,1,1,1,1,1,1,1,1,1,1",
          "L64": "179111112099046231634",
          "L128": "228420468776683272607",
          "gain": "433002377082066062603357900045451142226916670390272000000"
        },
        {
          "type": "2,2,2,2,2,1,1,1,1,1,1,1,1,1,1",
          "L64": "52772234307094315",
          "L128": "69974918556341839",
          "gain": "124626704363049370079612454410142704238846006067200000"
        },
        {
          "type": "4,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1",
          "L64": "14525041371226627977960056",
          "L128": "16325305725981882943964252",
          "gain": "3170433900036396580357315637682341729816081325929054208000000"
        },
        {
          "type": "3,2,2,2,2,1,1,1,1,1,1,1,1,1",
          "L64": "4049461568524477",
          "L128": "5386523354935131",
          "gain": "2181641564798553180416478647833207149813780480000000"
        }
      ]
    }
  ]
}
```
