import {readFileSync} from 'node:fs';
import {pathToFileURL} from 'node:url';
import {enumeratePG2Templates} from './enumerate-vector-host-signs.mjs';
import {literalSpecimen323} from './periodic-vector-rosters.mjs';
export function crosscheckVectorRosters(A,first,model,initial,templates){
 const {plus,minus,axis,rep,neg}=A,N=2187,period=model.period,two=new Map(),fixedLong=new Set(),anchors=[];
 function orbit(d,t){return Math.min(d,rep[plus(d,t)],rep[minus(d,t)])*N+t;}
 for(const [d,t] of initial)if(t&&d===Math.floor(orbit(d,t)/N)){
   const u=[d,rep[plus(d,t)],rep[minus(d,t)],rep[t]].sort((a,b)=>a-b);anchors.push(u);for(const x of u)fixedLong.add(x);
 }
 for(const P of [first,model.points])for(let i=2;i<27;i++)for(let j=1;j<i;j++)for(let k=0;k<j;k++){
  const x=P[i],y=P[j],z=P[k],d=axis(x,y),t=plus(z,plus(x,y));
  if(!t||t===d||t===neg[d])continue;
  const ds=[d,axis(y,z),axis(x,z),rep[t]].sort((a,b)=>a-b);two.set(ds.join(),ds);
 }
 const candidates=new Map(),shapeRows=templates.axes,byPair=new Map();
 for(let i=0;i<templates.templates.length;i++)for(const [d,t] of templates.templates[i]){
  const key=27*d+t;if(!byPair.has(key))byPair.set(key,[]);byPair.get(key).push(i);
 }
 const idx=new Int16Array(N),mem=new Uint32Array(N);let invocation=0,examined=0;
 const visited=new Set(),slots=new Int16Array(N);
 function examine(H){
  const ds=H.filter(x=>x&&rep[x]===x).sort((a,b)=>a-b),key=ds.join();
  if(visited.has(key))return;visited.add(key);invocation++;examined++;
  for(const q of H)mem[q]=invocation;
  for(const u of anchors){const n=u.reduce((sum,x)=>sum+(mem[x]===invocation?1:0),0);if(n&&n!==4)return;}
  const mandatory=new Map(),orbs=new Set();
  function add(d,t){if(mandatory.has(d)&&mandatory.get(d)!==t||initial.has(d)&&initial.get(d)!==t)return false;mandatory.set(d,t);if(t)orbs.add(orbit(d,t));return true;}
  for(const points of [first,model.points]){
    for(const p of points)slots[p]=-1;
    for(let i=0;i<points.length;i++)if(slots[points[i]]<0){
      const x=points[i],group=[x];slots[x]=i;
      for(let j=i+1;j<points.length;j++){const y=points[j];if(mem[minus(x,y)]===invocation){group.push(y);slots[y]=i;}}
      if(group.length===1)continue;if(group.length!==3)return;
      const [a,b,c]=group,t=plus(a,plus(b,c));
      for(const d of [axis(a,b),axis(a,c),axis(b,c)])if(!add(d,t))return;
    }
  }
  if(!orbs.size)return;
  const a=ds[0],b=ds[1],c=ds.find(c=>c!==a&&c!==b&&c!==rep[plus(a,b)]&&c!==rep[minus(a,b)]);
  const x=[0,a,neg[a]],y=[0,b,neg[b]],z=[0,c,neg[c]],forward=new Int16Array(27);
  for(let i=0;i<27;i++){const v=plus(x[i%3],plus(y[Math.floor(i/3)%3],z[Math.floor(i/9)]));forward[i]=v;idx[v]=i;}
  const tests=[...mandatory].map(([d,t])=>[rep[idx[d]],idx[t]]),candidateLists=tests.map(([d,t])=>byPair.get(27*d+t)||[]).sort((a,b)=>a.length-b.length);
  for(const i of candidateLists[0]){
    const p=templates.templates[i],D=new Map(p);if(tests.some(([d,t])=>D.get(d)!==t))continue;
    const short=p.filter(([,t])=>!t).map(([d])=>rep[forward[d]]);if(short.some(d=>fixedLong.has(d)))continue;
    const cap=new Set([1,period,...short]);let ok=true;
    for(const u of cap)for(const v of cap)if(u<v&&(cap.has(rep[plus(u,v)])||cap.has(rep[minus(u,v)])))ok=false;
    if(!ok)continue;
    candidates.set(key,[ds,[...orbs].sort((a,b)=>a-b)]);return;
  }
 }
 for(const Udirs of two.values()){
  const U=[0,...Udirs,...Udirs.map(x=>neg[x])],done=new Uint8Array(N);for(const x of U)done[x]=1;
  for(let v=1;v<N;v++)if(!done[v]){
    const vcos=U.map(x=>plus(v,x)),negcos=vcos.map(x=>neg[x]);for(const x of vcos)done[x]=1;for(const x of negcos)done[x]=1;
    examine([...U,...vcos,...negcos]);
  }
 }
 return {candidate_long_2spaces:two.size,distinct_3spaces_tested:examined,hosts:[...candidates.values()]};
}
if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href){
 const r=JSON.parse(readFileSync(process.argv[2])),e=literalSpecimen323(),m=e.models.find(x=>x.period===r.period),ts=enumeratePG2Templates(e.A);
 const got=crosscheckVectorRosters(e.A,e.first,m,e.orig,ts),expected=new Map(r.hosts.map(([ds,ms])=>[ds.join(),ms.join()]));
 for(const [ds,ms] of got.hosts){if(expected.get(ds.join())!==ms.join())throw Error('Invalid host or signed anchors');expected.delete(ds.join());}
 if(expected.size||got.hosts.length!==r.hosts.length)throw Error('The independent census missed a vector host');
 console.log(JSON.stringify({period:m.period,completed_templates:ts.templates.length,initial_pair_spans:got.candidate_long_2spaces,distinct_3spaces_tested:got.distinct_3spaces_tested,positive_hosts:got.hosts.length}));
}
