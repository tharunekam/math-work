# Gap-two repeated-fibre certificate: 1024-bin refinement

Disjoint W67 lower strand, root IN_PROGRESS. Use identical q,p and sixteen occupancy types. Monotone conditional failure gives a certified left Riemann lower sum; even endpoints reproduce all preceding 512-bin contributions exactly. Directed fixed point at scale 10^30, credit only positive additional savings against the pinned prior whole missing-weight numerator. Two independent invocations agreed on the lower bounds. No equal-profile merge, new theorem, exact density, or Lean proof of the numerical bound claimed.

Immutable inputs: full partition blob 03861eff2baa73e4eb662049bc66e309ff0bbfe5; prior 512-bin certificate blob 5ea122c18904dbf61955ab38ac94a35d65b26f15. Extract JS and pass these two Markdown files in order.

```js
function replay(input,old){
 const S=10n**30n,P=10n**9n,D=1024,ceil=(a,b)=>(a+b-1n)/b;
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
 const L512=a.p*(baseSum/512n)/S,L1024=a.p*(newSum/1024n)/S;
 if(L512!==BigInt(prev.L512)||BigInt(prev.gain)<=0n)throw Error("prior credited L512 mismatch "+r+" "+a.t);
 const gain=L1024>L512?a.W*(L1024-L512):0n;extra+=gain;
 details.push({type:a.t,L512:String(L512),L1024:String(L1024),gain:String(gain),merges:localMerges});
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
  "priorityBins": 1024,
  "hornerRegressionChecks": 720,
  "coalescenceRegressionChecks": 1200,
  "results": [
    {
      "r": 14,
      "g": 2,
      "q": 48,
      "previous": 919097787,
      "lower": 919097890,
      "upperNumerator": "27882850354880744299922356774222333100068325419014048",
      "upperDenominator": "344649238497994142121984000000000000000000000000000000",
      "additionalSavingNumerator": "35668787267261246165290433967536103194078208000",
      "states": 286720,
      "hornerTerms": 11118592,
      "mergeCount": 0,
      "mergedEndpoints": 0,
      "details": [
        {
          "type": "3,2,1,1,1,1,1,1,1,1,1",
          "L512": "34903822192989489651508171",
          "L1024": "35244709119447315810273864",
          "gain": "6155259027246511848986196568327094619224064000",
          "merges": 0
        },
        {
          "type": "3,1,1,1,1,1,1,1,1,1,1,1",
          "L512": "350346925576755735500149820",
          "L1024": "352568684369397871599700484",
          "gain": "26988076355804788317566032344528040849116364800",
          "merges": 0
        },
        {
          "type": "3,2,2,1,1,1,1,1,1,1",
          "L512": "473336348703882387942470",
          "L1024": "479581889843386371110693",
          "gain": "53418903586826165910435639302752016185344000",
          "merges": 0
        },
        {
          "type": "2,2,2,2,1,1,1,1,1,1",
          "L512": "3330907648670020972972",
          "L1024": "3380424186509742511968",
          "gain": "370581061594870804315056994408111229952000",
          "merges": 0
        },
        {
          "type": "3,2,2,2,1,1,1,1,1",
          "L512": "461859555392813754863",
          "L1024": "468951664914897010481",
          "gain": "10887640269974692337517289013779402752000",
          "merges": 0
        },
        {
          "type": "4,2,1,1,1,1,1,1,1,1",
          "L512": "24409982050681031898022253",
          "L1024": "24660546744027424422767315",
          "gain": "267888940629022607340081754285560412411392000",
          "merges": 0
        },
        {
          "type": "4,1,1,1,1,1,1,1,1,1,1",
          "L512": "357113369473213720102944512",
          "L1024": "359485510901385718858096660",
          "gain": "2141640498123877529045577747409309770828595200",
          "merges": 0
        },
        {
          "type": "3,3,1,1,1,1,1,1,1,1",
          "L512": "8838193255972764207786347",
          "L1024": "8925350259413752711871998",
          "gain": "62122073168354850945457339399923635679744000",
          "merges": 0
        }
      ]
    },
    {
      "r": 20,
      "g": 2,
      "q": 88,
      "previous": 953146692,
      "lower": 953146743,
      "upperNumerator": "36340694341956086001830445830479029860200328700711188804664895410400",
      "upperDenominator": "775627936381895764407110123826159026176000000000000000000000000000000",
      "additionalSavingNumerator": "39855998132254754474847863593073690741492442250193155891200000",
      "states": 584704,
      "hornerTerms": 42914816,
      "mergeCount": 0,
      "mergedEndpoints": 0,
      "details": [
        {
          "type": "2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1",
          "L512": "1518633107138322644768",
          "L1024": "1559183606336877871443",
          "gain": "1624650791624688777978724909063280975856779269401600000000",
          "merges": 0
        },
        {
          "type": "3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1",
          "L512": "22752271050690867355508355",
          "L1024": "23050644853013642850662715",
          "gain": "10088912094020448195243369429258820507623663712286539776000000",
          "merges": 0
        },
        {
          "type": "3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1",
          "L512": "362647930013718734245507",
          "L1024": "369987888430558892886932",
          "gain": "180968945474008743485384436275829478684349731724697600000000",
          "merges": 0
        },
        {
          "type": "3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1",
          "L512": "200224002940291919200409373",
          "L1024": "201875527283812736043582539",
          "gain": "29153323323393041852651199085542599474236735769928538521600000",
          "merges": 0
        },
        {
          "type": "3,2,2,2,1,1,1,1,1,1,1,1,1,1,1",
          "L512": "270897790519522876394",
          "L1024": "278442301675306378423",
          "gain": "66250940683190642249080154743897677241728403193856000000",
          "merges": 0
        },
        {
          "type": "2,2,2,2,2,1,1,1,1,1,1,1,1,1,1",
          "L512": "85193350086898609",
          "L1024": "87927105586394026",
          "gain": "19804987029938567481374047675929423648706347417600000",
          "merges": 0
        },
        {
          "type": "4,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1",
          "L512": "17754508293371513172825158",
          "L1024": "17999300998100782466546143",
          "gain": "431102847481966385683003341403764454977909482977505280000000",
          "merges": 0
        },
        {
          "type": "3,2,2,2,2,1,1,1,1,1,1,1,1,1",
          "L512": "6572470308180327",
          "L1024": "6785745488740459",
          "gain": "347994388426112014154821971387261396896931840000000",
          "merges": 0
        }
      ]
    }
  ]
}
```
