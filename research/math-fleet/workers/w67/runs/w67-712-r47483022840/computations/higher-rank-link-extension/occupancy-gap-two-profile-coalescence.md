# External-profile coalescence and 256-bin repeated-fibre certificate

Disjoint W67 lower strand, root IN_PROGRESS. Suppose two count variables c,d with nonnegative local weights A(c),B(d) have mutual factor b^(cd), and every external factor depends on them only through t=c+d. They can be replaced by one count t with weight C(t)=sum_(c+d=t) A(c)B(d)b^(cd). Indeed partition the finite double sum by total t and pull every external factor out of each fibre. This holds in arbitrary rank for any proper-class factorization where the external factors have this sufficient statistic; the gap-two pair product has this property when the two rows of the pair-blocking matrix agree off the two merged coordinates. If the external rows differ, replacing each pair of external factors by its componentwise minimum gives a rigorous lower bound, because all factors and weights are nonnegative and exponents are nonnegative. Repeated coalescences preserve the identity under the identical-profile condition. The internal b may be zero or one; no division is required, and 0^0=1.

The directed arithmetic below uses the prior gap-two proper-class decomposition and immutable p and q. At each priority endpoint, merge identical rows of the *rounded lower* cross-factor matrix; this is exact for that rounded matrix before subsequent downward rounding, even if the underlying exact rows differ. On even endpoints independently reproduce the prior Horner path; use the maximum of both certified lower estimates. At odd endpoints use the merged recursion if available, otherwise ordinary Horner. All products, powers, and positive weighted convolution are rounded down; complementary factors use upward-rounded nonblocking probabilities. The previous 128-bin receipt has strictly positive incremental savings on all 16 refined types, hence each previous L128 is above its initial upper comparator U. Credit only the nonnegative increase over L128; all other savings stay pinned. The whole prior numerator is not recomputed. The mathematical theorem does not assert that coalescence will always be possible or improve the approximation, nor that this is a global density optimum.

Inputs: full partition blob 03861eff2baa73e4eb662049bc66e309ff0bbfe5 and prior Horner certificate blob fe4a2c418b3928961a37716fec95286564cf26bd. Extract the following code, save as a JS file and pass those immutable Markdown inputs in order. Regressions check exact weighted convolution, its componentwise-minimum lower bound, and the prior Horner identities.

```js
function replay(input,old){
 const S=10n**30n,P=10n**9n,D=256,ceil=(a,b)=>(a+b-1n)/b;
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
 let checks=0,mergeChecks=0;
 for(let m=0;m<=4;m++)for(let n=0;n<=4;n++)for(let b=0;b<=2;b++)for(let x=0;x<=3;x++)for(let y=0;y<=3;y++){
 const A=Array.from({length:m+1},(_,c)=>bin(m,c)*BigInt(c+1)),B=Array.from({length:n+1},(_,d)=>bin(n,d)*BigInt(d+2)),W=Array(m+n+1).fill(0n);let exact=0n;
 for(let c=0;c<=m;c++)for(let d=0;d<=n;d++){let w=A[c]*B[d]*BigInt(b)**BigInt(c*d);W[c+d]+=w;exact+=w*BigInt(x)**BigInt(c)*BigInt(y)**BigInt(d)}
 const z=BigInt(Math.min(x,y));let lower=W.reduceRight((acc,w)=>acc*z+w,0n);if(lower>exact||(x===y&&lower!==exact))throw Error('coalescence regression');mergeChecks++
 }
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
 let extra=0n,states=0,hornerTerms=0,mergeCount=0,mergedEndpoints=0,details=[];
 for(let prev of previous.details){
 const a=rank.get(prev.type),A=[...a.a,...Array(q-a.a.length).fill(0)],{groups,singles,loops,pairs}=classes(A,get);
 let newSum=0n,baseSum=0n,localMerges=0;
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
 function coalesced(){
 const L=local.map(x=>x.slice()),B=groups.map((_,i)=>groups.map((_,h)=>i===h?S:crossBase[Math.max(i,h)][Math.min(i,h)]));let merges=0;
 while(true){let ii=-1,jj=-1;for(let i=0;i<L.length&&ii<0;i++)for(let h=0;h<i;h++){if(B[i].every((v,k)=>k===i||k===h||v===B[h][k])){ii=i;jj=h;break}}
 if(ii<0)break;
 const C=Array(L[ii].length+L[jj].length-1).fill(0n);
 for(let c=0;c<L[ii].length;c++)for(let d=0;d<L[jj].length;d++){let v=L[ii][c]*L[jj][d]/S;C[c+d]+=v*pow(B[ii][jj],c*d)/S}
 L[jj]=C;L.splice(ii,1);B.splice(ii,1);for(let row of B)row.splice(ii,1);merges++;
 }
 if(!merges)return null;mergeCount+=merges;localMerges+=merges;mergedEndpoints++;
 const ids=L.map((_,i)=>i).sort((i,j)=>L[i].length-L[j].length),cc=Array(L.length).fill(0);
 function rec(pos,weight){if(!weight)return 0n;let i=ids[pos],out=0n,z=S;
 for(let h=0;h<pos;h++){let l=ids[h];z=z*pow(B[i][l],cc[l])/S}
 if(pos===ids.length-1){for(let c=L[i].length-1;c>=0;c--){out=out*z/S+L[i][c];hornerTerms++}states++;return weight*out/S}
 for(let c=0;c<L[i].length;c++){cc[i]=c;out+=rec(pos+1,(weight*L[i][c]/S)*pow(z,c)/S)}return out
 }
 return rec(0,S)
 }
 const merged=coalesced();let v;
 if(j%2===0||merged===null){v=sum(0,S,true);if(j%2===0)baseSum+=v;if(merged!==null&&merged>v)v=merged}else v=merged;
 if(v>S)throw Error("probability >1");newSum+=v;
 }
 const L128=a.p*(baseSum/128n)/S,L256=a.p*(newSum/256n)/S;
 if(L128!==BigInt(prev.L128)||BigInt(prev.gain)<=0n)throw Error("prior credited L128 mismatch "+r+" "+a.t);
 const gain=L256>L128?a.W*(L256-L128):0n;extra+=gain;
 details.push({type:a.t,L128:String(L128),L256:String(L256),gain:String(gain),merges:localMerges});
 }
 const upper=BigInt(previous.upperNumerator)-extra;if(BigInt(previous.upperDenominator)!==den*S||upper<0n)throw Error("denominator");
 results.push({r,g,q,previous:previous.lower,lower:Number((den*S-upper)*P/(den*S)),upperNumerator:String(upper),upperDenominator:String(den*S),additionalSavingNumerator:String(extra),states,hornerTerms,mergeCount,mergedEndpoints,details})
 }
 return {scale:String(S),priorityBins:D,hornerRegressionChecks:checks,coalescenceRegressionChecks:mergeChecks,results}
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
  "priorityBins": 256,
  "hornerRegressionChecks": 720,
  "coalescenceRegressionChecks": 1200,
  "results": [
    {
      "r": 14,
      "g": 2,
      "q": 48,
      "previous": 919097173,
      "lower": 919097581,
      "upperNumerator": "27882956983644799737463111919027395030985660599609248",
      "upperDenominator": "344649238497994142121984000000000000000000000000000000",
      "additionalSavingNumerator": "140409614120332262908550245926155388097137100800",
      "states": 71680,
      "hornerTerms": 2779648,
      "mergeCount": 0,
      "mergedEndpoints": 0,
      "details": [
        {
          "type": "3,2,1,1,1,1,1,1,1,1,1",
          "L128": "32898261746904299638674368",
          "L256": "34227729167231911091681577",
          "gain": "24005662010666971541325395405361516538386432000",
          "merges": 0
        },
        {
          "type": "3,1,1,1,1,1,1,1,1,1,1,1",
          "L128": "337158659952793398674255013",
          "L256": "345923734249954445508722680",
          "gain": "106470826256874585154684103068727716952817254400",
          "merges": 0
        },
        {
          "type": "3,2,2,1,1,1,1,1,1,1",
          "L128": "436927136583828029431359",
          "L256": "460997336275229213565417",
          "gain": "205875463456274740361424349418790374068224000",
          "merges": 0
        },
        {
          "type": "2,2,2,2,1,1,1,1,1,1",
          "L128": "3043540559397965819848",
          "L256": "3233265759672985396396",
          "gain": "1419900687661074486996708787270512024576000",
          "merges": 0
        },
        {
          "type": "3,2,2,2,1,1,1,1,1",
          "L128": "420754617778853557462",
          "L256": "447882298087865490085",
          "gain": "41645778825569944195552713496736643072000",
          "merges": 0
        },
        {
          "type": "4,2,1,1,1,1,1,1,1,1",
          "L128": "22937821681454275738085912",
          "L256": "23913314467927268224551553",
          "gain": "1042939153435464210841310472714090905907456000",
          "merges": 0
        },
        {
          "type": "4,1,1,1,1,1,1,1,1,1,1",
          "L128": "343043169921887400137537543",
          "L256": "352392321768740636778651064",
          "gain": "8440694968916813780790137831571363437769830400",
          "merges": 0
        },
        {
          "type": "3,3,1,1,1,1,1,1,1,1",
          "L128": "8325618438052641684658777",
          "L256": "8665360477118826156529376",
          "gain": "242154720515666836116682536861142639520256000",
          "merges": 0
        }
      ]
    },
    {
      "r": 20,
      "g": 2,
      "q": 88,
      "previous": 953146389,
      "lower": 953146590,
      "upperNumerator": "36340813336232341860137667756972038216966519303941368305758783410400",
      "upperDenominator": "775627936381895764407110123826159026176000000000000000000000000000000",
      "additionalSavingNumerator": "155981846331668914101399792093486375875233607172924053299200000",
      "states": 146176,
      "hornerTerms": 10728704,
      "mergeCount": 0,
      "mergedEndpoints": 0,
      "details": [
        {
          "type": "2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1",
          "L128": "1289605785452733776583",
          "L256": "1439575548674530997656",
          "gain": "6008520224252650914871050354194623627821638629794816000000",
          "merges": 0
        },
        {
          "type": "3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1",
          "L128": "21007264353275767983413525",
          "L256": "22161986683888939554719566",
          "gain": "39044621196186849371584999243080093880862224541250984345600000",
          "merges": 0
        },
        {
          "type": "3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1",
          "L128": "320491083511138281710415",
          "L256": "348237235871142683163819",
          "gain": "684089970050919079109978946327829331860276412576268288000000",
          "merges": 0
        },
        {
          "type": "3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1",
          "L128": "190449094809762866815471828",
          "L256": "196940130176358049289926786",
          "gain": "114582175847620618323038092792939766255177001549815827660800000",
          "merges": 0
        },
        {
          "type": "3,2,2,2,1,1,1,1,1,1,1,1,1,1,1",
          "L128": "228420468776683272607",
          "L256": "256208203128220102868",
          "gain": "244013628216676731108041074194752757331332480712704000000",
          "merges": 0
        },
        {
          "type": "2,2,2,2,2,1,1,1,1,1,1,1,1,1,1",
          "L128": "69974918556341839",
          "L256": "79895553758792555",
          "gain": "71871113400431511523355904162964173562519629004800000",
          "merges": 0
        },
        {
          "type": "4,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1",
          "L128": "16325305725981882943964252",
          "L256": "17270574495845656821985957",
          "gain": "1664706710825944413086057597492194900817790747971235840000000",
          "merges": 0
        },
        {
          "type": "3,2,2,2,2,1,1,1,1,1,1,1,1,1",
          "L128": "5386523354935131",
          "L256": "6159352030935253",
          "gain": "1261000186503172898862197967166987387679600640000000",
          "merges": 0
        }
      ]
    }
  ]
}
```
