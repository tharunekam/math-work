function enumerateSixCycleLeave(type,cap=Infinity,include=false) {
 const id=Array.from({length:13},(_,i)=>i),edge=Array.from({length:13},()=>new Int16Array(13)),ends=[];
 for(let x=0;x<13;x++)for(let y=0;y<x;y++){edge[x][y]=edge[y][x]=ends.length;ends.push([x,y]);}
 const initial=[[0,1],[1,2],[2,3],[3,4],[4,5],[5,0]];
 const star=type===0?[[2,6],[3,7],[4,8],[9,10],[11,12]]:[[2,4],[3,6],[7,8],[9,10],[11,12]];
 const allowed=new Uint8Array(78).fill(1);
 for(const [x,y]of initial)allowed[edge[x][y]]=0;
 for(const [x,y]of star){allowed[edge[x][y]]=allowed[edge[0][x]]=allowed[edge[0][y]]=0;}
 const triples=[],triEdges=[],through=Array.from({length:78},()=>[]);
 for(let x=1;x<13;x++)for(let y=1;y<x;y++)for(let z=1;z<y;z++){
  const e=[edge[x][y],edge[x][z],edge[y][z]];if(!e.every(k=>allowed[k]))continue;
  const j=triples.length;triples.push([z,y,x]);triEdges.push(e);for(const k of e)through[k].push(j);
 }
 const deg=new Int16Array(78);for(let e=0;e<78;e++)deg[e]=through[e].length;
 const usable=new Uint8Array(triples.length).fill(1),chosen=[],out=[];let count=0,visits=0,cut=false;
 function search(){
  if(visits>=cap){cut=true;return;}visits++;
  if(chosen.length===19){count++;if(include)out.push([...star.map(r=>[0,...r]),...chosen.map(j=>triples[j])]);return;}
  let best=-1,min=100;
  for(let e=0;e<78;e++)if(allowed[e]){if(deg[e]<min){min=deg[e];best=e;}if(!min)return;}
  if(best<0)throw Error('premature cover');
  for(const j of through[best])if(usable[j]){
   const changes=[];for(const e of triEdges[j]){allowed[e]=0;for(const q of through[e])if(usable[q]){
    usable[q]=0;changes.push(q);for(const f of triEdges[q])deg[f]--;}}
   chosen.push(j);search();chosen.pop();
   for(const q of changes){usable[q]=1;for(const f of triEdges[q])deg[f]++;}for(const e of triEdges[j])allowed[e]=1;if(cut)return;
  }
 }
 search();return {type,visits,cut,count,out};
}
function classifySixCycleLeave(){
 const raw=[enumerateSixCycleLeave(0,Infinity,true),enumerateSixCycleLeave(1,Infinity,true)];
 const key=lines=>lines.map(r=>r.reduce((s,x)=>s+(1<<x),0)).sort((a,b)=>a-b).join(',');
 const database=new Map(raw.flatMap(d=>d.out.map(t=>[key(t),t]))),seen=new Set(),models=[];
 const perms=a=>a.length?a.flatMap(x=>perms(a.filter(y=>y!==x)).map(b=>[x,...b])):[[]];
 const stars=[[[2,6],[3,7],[4,8],[9,10],[11,12]],[[2,4],[3,6],[7,8],[9,10],[11,12]]];
 for(const [id,T] of database){
  if(seen.has(id))continue;const normalizedImages=new Set(),automorphisms=new Set();
  for(let z=0;z<6;z++)for(const orientation of [1,5]){
   const f=Array(13).fill(-1);for(let x=0;x<6;x++)f[x]=(orientation*(x-z+6))%6;
   const pairs=T.filter(s=>s.includes(z)).map(s=>s.filter(x=>x!==z)),outerPairs=pairs.filter(q=>q[0]>=6&&q[1]>=6);
   const type=outerPairs.length===2?0:1;if(outerPairs.length!==2&&outerPairs.length!==3)throw Error('star profile');
   const target=stars[type],outTargets=target.filter(q=>q[0]>=6),mixed=target.filter(q=>q[0]<6&&q[1]>=6);
   for(const q of pairs){const inner=q.filter(x=>x<6),outer=q.filter(x=>x>=6);
    if(inner.length===1){const p=mixed.find(([x,y])=>x===f[inner[0]]);if(!p)throw Error('star mismatch');f[outer[0]]=p[1];}
    if(inner.length===2&&[...inner.map(x=>f[x])].sort().join()!=='2,4')throw Error('bad internal pair');
   }
   for(const order of perms(outTargets))for(let flip=0;flip<(1<<outerPairs.length);flip++){
    for(let j=0;j<outerPairs.length;j++){const a=(flip>>j)&1;f[outerPairs[j][0]]=order[j][a];f[outerPairs[j][1]]=order[j][1-a];}
    const k=key(T.map(s=>s.map(x=>f[x])));if(!database.has(k))throw Error('normalization outside supplied set');
    normalizedImages.add(k);seen.add(k);if(k===id)automorphisms.add(f.join());
   }
  }
  let pasches=0;
  for(let i=0;i<24;i++)for(let j=0;j<i;j++)for(let k=0;k<j;k++)for(let l=0;l<k;l++){
   const q=[T[i],T[j],T[k],T[l]],u=[...new Set(q.flat())];if(u.length===6&&u.every(x=>q.filter(s=>s.includes(x)).length===2))pasches++;}
  models.push({lines:T,normalized:normalizedImages.size,aut:automorphisms.size,pasches});
 }
 if(seen.size!==database.size||database.size!==28576)throw Error('incomplete orbit');
 return models;
}
function templateActions(lines){
 const T=Array.from({length:13},(_,x)=>Array.from({length:13},(_,y)=>x===y?x:255));
 for(const [a,b,c] of lines){T[a][b]=T[b][a]=c;T[a][c]=T[c][a]=b;T[b][c]=T[c][b]=a;}
 const autos=[];
 for(let u=0;u<13;u++)for(let v=0;v<13;v++)for(let w=0;w<13;w++){
  if(new Set([u,v,w]).size!==3)continue;const p=Array(13).fill(255);p[0]=u;p[1]=v;p[3]=w;let good=true,change=true;
  while(change&&good){change=false;for(let a=0;a<13&&good;a++)if(p[a]!==255)for(let b=0;b<13&&good;b++)if(p[b]!==255){
   const c=T[a][b],d=T[p[a]][p[b]];if(p[c]===255){if(p.includes(d))good=false;else{p[c]=d;change=true;}}else if(p[c]!==d)good=false;}}
  if(good){if(p.includes(255))throw Error('nongenerating');autos.push(p);}
 }
 return autos;
}
function twoHoleTemplates(systems) {
 let result=[];for(const [type,T] of systems.entries()){const G=templateActions(T),key=l=>l.reduce((a,x)=>a|(1<<x),0),index=new Map(T.map((r,i)=>[key(r),i]));
  const acts=G.map(p=>T.map(r=>index.get(key(r.map(x=>p[x])))));const seen=new Set();
  for(let i=0;i<26;i++)for(let j=0;j<i;j++){
   const code=i*26+j;if(seen.has(code))continue;let orbit=new Set(acts.map(p=>26*Math.max(p[i],p[j])+Math.min(p[i],p[j])));for(const v of orbit)seen.add(v);
   const meet=T[i].some(x=>T[j].includes(x));result.push({type,holes:[i,j],meet,orbit:orbit.size,lines:T.filter((_,s)=>s!==i&&s!==j)});
  }
  if(seen.size!==325)throw Error('uncovered hole pair');
 }return result;
}

const fs=require('node:fs'),path=require('node:path');
const S=JSON.parse(fs.readFileSync(path.join(__dirname,'../../disjoint-plane-walks/local-lines.mjs'),'utf8').match(/const designs=(.*)/)[1]);
const report={sixCycle:classifySixCycleLeave(),twoTriangles:twoHoleTemplates(S)};
const expected=JSON.parse(fs.readFileSync(path.join(__dirname,'partial24.json'),'utf8'));
if(JSON.stringify(report)!==JSON.stringify(expected))throw Error('template mismatch');
console.log(report.sixCycle.length,report.twoTriangles.length,report.sixCycle.length+report.twoTriangles.length);
