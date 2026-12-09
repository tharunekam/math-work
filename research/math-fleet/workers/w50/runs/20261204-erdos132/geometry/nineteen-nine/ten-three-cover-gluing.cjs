'use strict';
const {E6,resolver}=require('./seven-core-transversal-index.cjs');
const {canonicalMetric}=require('./canonical-small-metric.cjs');
const seq=n=>Array.from({length:n},(_,i)=>i);
function subsets(n,k){const out=[];function rec(S,start){if(S.length===k){out.push(S.slice());return;}for(let i=start;i<n;i++){S.push(i);rec(S,i+1);S.pop();}}rec([],0);return out;}
function searchBook(group,D,m,small,cap=Infinity,octads=null){
 const u=10-m,k=m-3,idx=Array.from({length:10},()=>[]);let serial=0;
 for(let a=0;a<10;a++)for(let b=a+1;b<10;b++)idx[a][b]=idx[b][a]=serial++;
 const K=edge=>idx[u+edge[0]][u+edge[1]],edgeT=new Set(D.map(K)),bases=subsets(m,k).filter(S=>S.every((a,i)=>S.slice(i+1).every(b=>!edgeT.has(K([a,b])))));
 let known=new Set([...edgeT]),points=new Set(),U=seq(u);for(const [i,j]of subsets(u,2))known.add(idx[i][j]);
 const todo=bases.slice(),steps=[],allTests=[...subsets(10,8),...subsets(10,7)].map(P=>({P,eds:subsets(P.length,2).map(([a,b])=>idx[P[a]][P[b]]),base:P.length===7?E6.map(([a,b])=>idx[P[a]][P[b]]):null,spokes:P.length===7?P.slice(0,6).map(i=>idx[i][P[6]]):null}));
 function tests(){const ready=[];for(let j=allTests.length-1;j>=0;j--)if(allTests[j].eds.every(e=>known.has(e)))ready.push(allTests.splice(j,1)[0]);return ready.sort((a,b)=>b.P.length-a.P.length);}
 while(todo.length){todo.sort((a,b)=>b.filter(i=>points.has(i)).length-a.filter(i=>points.has(i)).length);const S=todo.shift(),indices=S.map(v=>45+v).concat(subsets(k,2).map(([a,b])=>K([S[a],S[b]]))),fixed=indices.map((v,i)=>(v>=45?points.has(v-45):known.has(v))?i:-1).filter(v=>v>=0);
  const mo=indices.map((v,i)=>fixed.includes(i)?null:[i,v]).filter(Boolean);
  for(const a of S){points.add(a);for(const j of U)known.add(idx[j][u+a]);}for(const h of indices.slice(k))known.add(h);
  steps.push({S,indices,fixed,mo,tests:tests()});
 }
 const orphan=seq(m).filter(a=>!points.has(a));if(orphan.length&&!octads)return {open:'endpoint absent from every maximum independent set',orphan};
 for(let e=0;e<45;e++)if(!known.has(e)){known.add(e);steps.push({free:e,tests:tests()});}
 const Q=Int16Array.from({length:45+m},()=>-1),raw=group.base;let h=0;for(const [a,b]of subsets(u,2))Q[idx[a][b]]=raw[h++];for(const e of edgeT)Q[e]=6;
 const decode=new Map();function radial(t){if(!decode.has(t)){let v=t,c=Array(u);for(let i=u-1;i>=0;i--){c[i]=v%6;v=Math.floor(v/6);}decode.set(t,c);}return decode.get(t);}
 const assoc=new Map();function index(fixed){const key=fixed.join(',');if(assoc.has(key))return assoc.get(key);const tab=new Map();for(const r of group.rows){const key=fixed.map(i=>r[i]).join(',');let list=tab.get(key);if(!list){list=[];tab.set(key,list);}list.push(r);}assoc.set(key,tab);return tab;}
 const colors=1+Math.max(...group.base),hues=Array.from({length:6},(_,i)=>i);function canonicalStart(r){
  let next=colors;const used=new Set(hues.slice(0,colors));
  for(const x of r.slice(0,k).flatMap(radial).concat(r.slice(k))){if(used.has(x))continue;if(x!==next)return false;next++;used.add(x);}return true;
 }
 const octadSet=octads?new Set(octads):null,octadCache=new Map();
 const result={nodes:0,complete:0,missedPalette:0,missedBook:0,partial:false,words:[]},words=new Set(),R=resolver(small),sevenCache=new Map();
 function valid(tests){for(const t of tests){let mask=0;for(const e of t.eds)mask|=1<<Q[e];if(mask===127){if(octadSet&&t.P.length===8){const cc=Array(7).fill(0),vv=t.eds.map(e=>Q[e]);for(const v of vv)cc[v]++;if(cc.includes(1)){const tag=vv.join('');let ok=octadCache.get(tag);if(ok===undefined){ok=octadSet.has(canonicalMetric(vv,8));if(octadCache.size<300000)octadCache.set(tag,ok);}if(!ok){result.missedOctad=(result.missedOctad||0)+1;return false;}}}continue;}if(t.P.length===8){result.missedPalette++;return false;}
  const key=t.eds.map(e=>Q[e]).join('');let ok=sevenCache.get(key);if(ok===undefined){ok=R.accepts(t.base.map(e=>Q[e]),t.spokes.map(e=>Q[e]));if(sevenCache.size<300000)sevenCache.set(key,ok);}
  if(!ok){result.missedBook++;return false;}
 }return true;}
 function rec(j){
  if(result.nodes++>=cap){result.partial=true;return;}
  if(j===steps.length){result.complete++;words.add(canonicalMetric(Array.from(Q.slice(0,45)),10));return;}
  const t=steps[j];if(t.free!==undefined){for(let c=0;c<6;c++){Q[t.free]=c;if(valid(t.tests))rec(j+1);}Q[t.free]=-1;return;}
  const opts=index(t.fixed).get(t.fixed.map(i=>Q[t.indices[i]]).join(','))||[];
  for(const r of opts){if(j===0&&!canonicalStart(r))continue;
   for(const [i,v]of t.mo){Q[v]=r[i];if(v>=45){const row=radial(r[i]);for(const a of U)Q[idx[a][u+v-45]]=row[a];}}
   if(valid(t.tests))rec(j+1);
  }for(const [i,v]of t.mo){Q[v]=-1;if(v>=45)for(const a of U)Q[idx[a][u+v-45]]=-1;}
 }rec(0);result.words=[...words];return result;
}
module.exports={searchBook};
