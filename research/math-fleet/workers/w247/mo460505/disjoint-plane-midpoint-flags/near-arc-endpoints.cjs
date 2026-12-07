function traceMasks(models,secants,anchor) {
 const key=d=>{let k=0;const a=Array(7).fill(0);for(const n of d)a[n]++;for(const v of a)k=16*k+v;return k;};
 const targets=new Set();
 for(const m of models)for(let mask=0;mask<8192;mask++){const d=new Uint8Array(13);
  for(const l of m.lines)if(l.every(x=>mask>>x&1))for(const x of l)d[x]++;
  targets.add(key([...d].filter((_,i)=>mask>>i&1)));
 }
 const incidence=Array.from({length:28},(_,i)=>secants.flatMap((l,j)=>l.includes(i)?[j]:[])),order=Array.from({length:28},(_,i)=>i).sort((a,b)=>a===anchor?-1:b===anchor?1:incidence[b].filter(k=>k<13).length-incidence[a].filter(k=>k<13).length);
 const rem=Array.from({length:29},()=>new Int8Array(13));for(let i=27;i>=0;i--){rem[i].set(rem[i+1]);for(const j of incidence[order[i]])if(j<13)rem[i][j]++;}
 const degree=new Int8Array(secants.length),chosen=[],accepted=[];let examined=0;
 function rec(i,mask){
  if(chosen.length>13)return;for(let j=0;j<13;j++)if(degree[j]===2&&!rem[i][j])return;
  if(i===28){examined++;const hist=key(chosen.map(x=>incidence[x].filter(j=>degree[j]===3).length));if(targets.has(hist))accepted.push(mask);return;}
  if(i)rec(i+1,mask);const x=order[i],f=incidence[x];
  if(f.some(j=>degree[j]>=3))return;for(const j of f)degree[j]++;chosen.push(x);rec(i+1,mask|1<<x);chosen.pop();for(const j of f)degree[j]--;
 }
 rec(0,0);return {masks:accepted,examined};
}
function incidenceData(models,w,anchor) {
 const secants=[...w.zeroBlocks,w.twoBlock,...w.threeBlocks].map(l=>l.filter(i=>i<28));
 const trace=traceMasks(models,secants,anchor),rays=Array.from({length:28},(_,i)=>i).filter(x=>x!==anchor),pairs=rays.flatMap((b,j)=>rays.slice(0,j).map(a=>[a,b]));
 const stars=secants.filter(l=>l.includes(anchor)).map(l=>l.filter(x=>x!==anchor).sort((a,b)=>a-b));
 const pairLocal=pairs.map(([x,y])=>stars.findIndex(l=>l.includes(x)&&l.includes(y)));
 const cols=trace.masks.map(mask=>({mask,local:stars.map(l=>l.reduce((n,x,i)=>n|((mask>>x&1)<<i),0)),coordinates:pairs.flatMap(([a,b],j)=>(mask>>a&1)&&(mask>>b&1)?[j]:[])}));
 return {anchor,stars,pairs,pairLocal,cols,examined:trace.examined};
}
function profileLists(stars) {
 const edge=[];for(let j=1;j<5;j++)for(let i=0;i<j;i++)edge.push([i,j]);
 const full=[],deg=[0,0,0,0,0],current=[];
 function extend(k){if(k===edge.length){if(deg.every(v=>v===2))full.push(current.slice());return;}
  const [a,b]=edge[k],max=2-Math.max(deg[a],deg[b]);for(let v=0;v<=max;v++){deg[a]+=v;deg[b]+=v;current.push(v);extend(k+1);current.pop();deg[a]-=v;deg[b]-=v;}}
 extend(0);
 return stars.map(star=>{const n=star.length,out=new Map();for(const row of full){const weights=edge.flatMap(([a,b],i)=>b<n?[row[i]]:[]),allow=[1];
  for(let m=1;m<(1<<n);m++){const selected=Array.from({length:n},(_,i)=>i).filter(i=>m>>i&1);let okay=false;
   if(selected.length===1){const a=selected[0];okay=edge.some(([i,j],e)=>row[e]&&((i===a&&j>=n)||(j===a&&i>=n)));}
   if(selected.length===2){const [a,b]=selected;okay=!!weights[b*(b-1)/2+a];}
   allow[m]=Number(okay);
  }
  out.set(weights.join(','),{weights,allow});
 }return [...out.values()];});
}
function targetPrime(D,lists,choice,p){
 return D.pairs.map(([a,b],i)=>{const k=D.pairLocal[i];if(k<0)return 4%p;
  const l=D.stars[k],s=l.indexOf(a),t=l.indexOf(b);let u=Math.min(s,t),v=Math.max(s,t);
  return (12*lists[k][choice[k]].weights[v*(v-1)/2+u])%p;
 });
}
function ordinaryCheck(models,w,certificate) {
 const D=incidenceData([models[0]],w,0),lists=profileLists(D.stars),choice=[20,17,1,0,0];
 const target=[...targetPrime(D,lists,choice,1000003),...Array(27).fill(24)];
 const rays=Array.from({length:28},(_,i)=>i).filter(x=>x!==D.anchor);
 const usable=D.cols.filter(c=>c.local.every((v,j)=>lists[j][choice[j]].allow[v])).map(c=>[...c.coordinates,...rays.flatMap((x,j)=>(c.mask>>x)&1?[351+j]:[])]);
 const scores=usable.map(c=>c.reduce((v,j)=>v+certificate.coeff[j],0));
 const cap=Math.max(...scores),required=target.reduce((v,a,j)=>v+a*certificate.coeff[j],0);
 if(certificate.coeff.length!==378||!certificate.coeff.every(Number.isSafeInteger)||cap!==200||required!==26144||130*cap>=required)throw Error('failed Farkas witness '+[cap,required]);
 return {root:0,endpointProfile:choice,stars:D.stars,localEdgeWeights:lists.map((l,j)=>l[choice[j]].weights),examined:D.examined,cyclicTraces:D.cols.length,permitted:usable.length,coordinates:target.length,physicalPlanes:130,maximum:cap,required,bound:130*cap};
}
function localCalculations(models) {
 const vertices=Array.from({length:13},(_,i)=>i);
 function calc(m) {
  const mask=t=>t.reduce((s,i)=>s|(1<<i),0),has=(a,b)=>a.every(x=>b.includes(x)),blocked=m.lines.map(mask);
  const caps=[];for(let v=0;v<8192;v++)if(!blocked.some(b=>(v&b)===b))caps.push(v);
  const covers=new Set;for(const x of caps)for(const y of caps)covers.add(x|y);
  const count=Array(14).fill(0),holes={};for(const s of covers){const n=vertices.filter(i=>s>>i&1).length;count[n]++;
   if(n===11){const hole=vertices.filter(i=>!(s>>i&1)),l=m.lines.find(b=>has(hole,b)),k=m.pasches.filter(p=>p.includes(l)).length;holes[k]=(holes[k]||0)+1;}}
  const stats={}, matchPairs=new Set, singles=new Set;let highCount=0,lowCount=0;
  for(const a of vertices){const rays=m.lines.filter(l=>l.includes(a)),idx=x=>rays.findIndex(l=>l.includes(x));
   for(let e=0;e<6;e++){const adjacent=new Set([e]);for(const p of m.pasches){
    const incident=p.filter(l=>l.includes(a));if(incident.length!==2||!incident.includes(rays[e]))continue;
    adjacent.add(rays.indexOf(incident.find(l=>l!==rays[e])));
   }
   const C=rays.map((_,i)=>i).filter(i=>!adjacent.has(i)),ends=rays[e].filter(z=>z!==a),weights=[];
   for(const p of ends){const lines=m.lines.filter(l=>l.includes(p)&&l!==rays[e]),colors=Array(3).fill(0),w=Array(C.length*(C.length-1)/2).fill(0);
    for(const l of lines){const q=l.filter(v=>v!==p).map(v=>idx(v));const cc=q.filter(v=>C.includes(v)).map(x=>C.indexOf(x)).sort((u,v)=>u-v);
    colors[cc.length]++;if(cc.length===2)w[cc[1]*(cc[1]-1)/2+cc[0]]++;}
    const key=[adjacent.size-1,...colors].join(',');stats[key]=(stats[key]||0)+1;weights.push(w);
   }
   if(C.length===4){lowCount++;if(m===models[0]&&weights[0].some((v,j)=>v&&weights[1][j]))throw Error('low endpoints share matching');for(const w of weights)singles.add(w.join(','));function permute(a){return a.length?a.flatMap((x,i)=>permute(a.filter((_,j)=>j!==i)).map(p=>[x,...p])):[[]];}
    for(const perm of permute([0,1,2,3])){const re=weights.map(w=>{const row=[];for(let j=1;j<4;j++)for(let i=0;i<j;i++){
     const a=Math.min(perm[i],perm[j]),b=Math.max(perm[i],perm[j]);row.push(w[b*(b-1)/2+a]);}return row.join(',');});
     matchPairs.add(re.sort().join('|'));}}
   if(C.length===2)highCount++;
  }}
  return {caps:caps.length,twoCaps:count,holes,stats,lowCount,highCount,singles:[...singles].sort(),pairs:[...matchPairs].sort()};
 }
 return models.map(calc);
}
const {models}=require('./pasch-cone-fillings.cjs');
const w=require('./near-arc-38.json');
const proof=require('./near-arc-endpoints-certificate.json');
const result=ordinaryCheck(models,w,proof);
const local=localCalculations(models).map(({caps,twoCaps,holes,stats,singles,pairs},i)=>({caps,twoCaps,holes,stats,...(i?{}:{lowProfiles:singles.length,oppositePairs:pairs.length})}));
if(local[0].oppositePairs!==12||local[0].lowProfiles!==6||local[0].twoCaps[11]!==39||local[1].twoCaps[11]!==24)throw Error('local flag model discrepancy');
console.log(JSON.stringify({ordinary:result,local},null,2));
