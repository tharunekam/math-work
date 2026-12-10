# Gap-two repeated-fibre certificate: 512-bin refinement

Disjoint W67 lower strand, root IN_PROGRESS. This is a numerical refinement of the all-rank selected-child monotone priority failure estimator, not an exact limiting-density solution. Use the same occupancy probabilities and fibre counts and all sixteen previously refined types. The left endpoint average on the dyadic refinement is a lower bound because the failure event is increasing in the priority threshold. At even endpoints the preceding 256-bin Horner computation is reproduced literally. All factors and products use the prior directed fixed-point arithmetic at scale 10^30; the complement of an upward-rounded nonblocking probability is downward-rounded. At each endpoint the coalescence procedure remains valid, though no identical profiles occur in the reported cases. Credit only positive increases over the already credited 256-bin contribution. The prior entire missing-weight numerator is pinned, not independently recomputed. No new probability theorem or Lean verdict is claimed.

Immutable input blobs: full partition 03861eff2baa73e4eb662049bc66e309ff0bbfe5 and preceding profile coalescence bdf955c7bb618501799073937d5389c6519b1bfd. Extract the JS and pass these Markdown files in order.

```js
function replay(input,old){
 const S=10n**30n,P=10n**9n,D=512,ceil=(a,b)=>(a+b-1n)/b;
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
 const L256=a.p*(baseSum/256n)/S,L512=a.p*(newSum/512n)/S;
 if(L256!==BigInt(prev.L256)||BigInt(prev.gain)<=0n)throw Error("prior credited L256 mismatch "+r+" "+a.t);
 const gain=L512>L256?a.W*(L512-L256):0n;extra+=gain;
 details.push({type:a.t,L256:String(L256),L512:String(L512),gain:String(gain),merges:localMerges});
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
  "priorityBins": 512,
  "hornerRegressionChecks": 720,
  "coalescenceRegressionChecks": 1200,
  "results": [
    {
      "r": 14,
      "g": 2,
      "q": 48,
      "previous": 919097581,
      "lower": 919097787,
      "upperNumerator": "27882886023668011561168522064656300636171519497222048",
      "upperDenominator": "344649238497994142121984000000000000000000000000000000",
      "additionalSavingNumerator": "70959976788176294589854371094394814141102387200",
      "states": 143360,
      "hornerTerms": 5559296,
      "mergeCount": 0,
      "mergedEndpoints": 0,
      "details": [
        {
          "type": "3,2,1,1,1,1,1,1,1,1,1",
          "L256": "34227729167231911091681577",
          "L512": "34903822192989489651508171",
          "gain": "12207941628314688911751815606980428246822912000",
          "merges": 0
        },
        {
          "type": "3,1,1,1,1,1,1,1,1,1,1,1",
          "L256": "345923734249954445508722680",
          "L512": "350346925576755735500149820",
          "gain": "53729246243732301743291402789967254606389248000",
          "merges": 0
        },
        {
          "type": "3,2,2,1,1,1,1,1,1,1",
          "L256": "460997336275229213565417",
          "L512": "473336348703882387942470",
          "gain": "105537134502843398515914384481434203203584000",
          "merges": 0
        },
        {
          "type": "2,2,2,2,1,1,1,1,1,1",
          "L256": "3233265759672985396396",
          "L512": "3330907648670020972972",
          "gain": "730750501938837983653993831763153190912000",
          "merges": 0
        },
        {
          "type": "3,2,2,2,1,1,1,1,1",
          "L256": "447882298087865490085",
          "L512": "461859555392813754863",
          "gain": "21457557729939157575757896075369172992000",
          "merges": 0
        },
        {
          "type": "4,2,1,1,1,1,1,1,1,1",
          "L256": "23913314467927268224551553",
          "L512": "24409982050681031898022253",
          "gain": "531007584555203519870160854229877217971200000",
          "merges": 0
        },
        {
          "type": "4,1,1,1,1,1,1,1,1,1,1",
          "L256": "352392321768740636778651064",
          "L512": "357113369473213720102944512",
          "gain": "4262303603569631603127689586322982467281715200",
          "merges": 0
        },
        {
          "type": "3,3,1,1,1,1,1,1,1,1",
          "L256": "8665360477118826156529376",
          "L512": "8838193255972764207786347",
          "gain": "123188385441956636156158120684998877069824000",
          "merges": 0
        }
      ]
    },
    {
      "r": 20,
      "g": 2,
      "q": 88,
      "previous": 953146590,
      "lower": 953146692,
      "upperNumerator": "36340734197954218256584920678342622933891070193153438997820786610400",
      "upperDenominator": "775627936381895764407110123826159026176000000000000000000000000000000",
      "additionalSavingNumerator": "79138278123603552747078629415283075449110787929307937996800000",
      "states": 292352,
      "hornerTerms": 21457408,
      "mergeCount": 0,
      "mergedEndpoints": 0,
      "details": [
        {
          "type": "2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1",
          "L256": "1439575548674530997656",
          "L512": "1518633107138322644768",
          "gain": "3167431412205412118318699489071369112950325177032704000000",
          "merges": 0
        },
        {
          "type": "3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1",
          "L256": "22161986683888939554719566",
          "L512": "22752271050690867355508355",
          "gain": "19959282754646148081786086950960331356796781137001735782400000",
          "merges": 0
        },
        {
          "type": "3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1",
          "L256": "348237235871142683163819",
          "L512": "362647930013718734245507",
          "gain": "355300122211476313875961225966542196937244432869031936000000",
          "merges": 0
        },
        {
          "type": "3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1",
          "L256": "196940130176358049289926786",
          "L512": "200224002940291919200409373",
          "gain": "57968146104194405729894782610387412294825035885239694131200000",
          "merges": 0
        },
        {
          "type": "3,2,2,2,1,1,1,1,1,1,1,1,1,1,1",
          "L256": "256208203128220102868",
          "L512": "270897790519522876394",
          "gain": "128994306301171863563416066283037931886888174321664000000",
          "merges": 0
        },
        {
          "type": "2,2,2,2,2,1,1,1,1,1,1,1,1,1,1",
          "L256": "79895553758792555",
          "L512": "85193350086898609",
          "gain": "38380457793230848002887801775084353201510982451200000",
          "merges": 0
        },
        {
          "type": "4,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1",
          "L256": "17270574495845656821985957",
          "L512": "17754508293371513172825158",
          "gain": "852252677778486175257343045438815851707317389393768448000000",
          "merges": 0
        },
        {
          "type": "3,2,2,2,2,1,1,1,1,1,1,1,1,1",
          "L256": "6159352030935253",
          "L512": "6572470308180327",
          "gain": "674072069051725464086817566715218669941370880000000",
          "merges": 0
        }
      ]
    }
  ]
}
```
