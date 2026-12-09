'use strict';
const {graphOrbits}=require('./diameter-blocks.cjs');
const {layout}=require('./primary-eight-one-outsider-edge.cjs');
const {reduce}=require('./primary-ten-outsider-count.cjs');
const {catalogue}=require('./primary-ten-no-outsider-catalog.cjs');
const {matcher}=require('./primary-ten-cyclic-outsiders.cjs');
const positions=Array.from({length:1024},(_,m)=>Array.from({length:10},(_,i)=>i).filter(i=>(m>>i)&1));
const bits=m=>positions[m];
const pop=m=>positions[m].length;
const primary=new Map();
let orbits;
function board(i){
 if(!orbits)orbits=graphOrbits(10,9,11);
 if(!primary.has(i)){const q=layout(10,orbits[i]);primary.set(i,{q,W:reduce(q).W});}
 return primary.get(i);
}
const key=a=>a.slice().sort((x,y)=>x-y).join(',');
const pairMask=(u,v)=>(1<<u)|(1<<v);
const left=m=>((m<<1)|(m>>9))&1023;
const right=m=>(m>>1)|((m&1)<<9);
function geometricMasks(i,q,original,H,edges){
 const old=orbits[i];
 const adj=Array(10).fill(0);
 for(const [a,b] of old){adj[a]|=1<<b;adj[b]|=1<<a;}
 const cuts=edges.map(mask=>{const [a,b]=bits(mask);let inside=0;
  for(let v=a+1;v<b;v++)inside|=1<<v;
  return {inside,eligible:1023&~(mask|adj[a]|adj[b])};
 });
 const valid=original.filter(w=>pop(w&~left(w))<=1&&cuts.every(({inside,eligible})=>!(w&eligible&inside)||!(w&eligible&~inside)));
 return reduce({...q,patterns:valid});
}
function solve(i,H,cat,geometric=false,ordered=null,onModel=null){
 const {q,W:original}=board(i),T=q.signed;
 const E=q.H.filter((e,j)=>(H>>j)&1),edges=new Set(E),adj=bits(1023).map(v=>E.reduce((s,e)=>e&(1<<v)?s|(e^(1<<v)):s,0));
 const orderOK=ordered?matcher(T,E,ordered):null;
 const reduced=geometric?geometricMasks(i,q,original,H,E):{W:original};
 if(reduced.witness)return {nodes:0,models:0,disjointHits:true};
 const W=reduced.W;
 const dom=T.map(t=>{
  const old=bits(t),allowed=new Set(W.map(s=>s&t));
  let h=0,k=0;for(let a=0;a<5;a++)for(let b=a+1;b<5;b++,k++)if(edges.has(pairMask(old[a],old[b])))h|=1<<k;
  return (cat.get(h)||[]).map(row=>row.map(x=>old.reduce((s,v,j)=>s|(((x>>j)&1)<<v),0)))
   .filter(row=>row.every(s=>allowed.has(s))&&old.every(v=>row.some(s=>(s>>v)&1)));
 });
 if(dom.some(d=>!d.length))return {nodes:0,models:0};
 const start=dom.reduce((best,d,j)=>d.length<dom[best].length?j:best,0);
 const order=bits(T[start]).slice(),plans=[];
 let cur=T[start];
 while(cur!==1023){
  const remaining=bits(1023^cur);
  const cost=v=>T.reduce((total,t,j)=>total+((t>>v)&1)*2**(pop(t&cur)*2)/dom[j].length,0);
  const v=remaining.reduce((x,y)=>cost(x)>=cost(y)?x:y);
  order.push(v);cur|=1<<v;
  const filters=T.flatMap((t,j)=>{
   if(!((t>>v)&1))return [];
   const mask=t&cur;
   return [{mask,keys:new Set(dom[j].map(a=>key([...a.map(s=>s&mask),0,0,0,0])))}];
  }).sort((a,b)=>a.keys.size-b.keys.size);
  plans.push({v,cur,filters,allowed:new Set(W.map(w=>w&cur))});
 }
 const oldPairs=[];
 for(let a=0;a<10;a++)for(let b=a+1;b<10;b++){
  const c=pop(adj[a]&adj[b]);if(c>1)return {nodes:0,models:0};
  oldPairs.push([pairMask(a,b),1-c]);
 }
 const squareFree=row=>oldPairs.every(([e,k])=>row.reduce((n,w)=>n+Number((w&e)===e),0)<=k);
 let nodes=0,models=0,maxEdges=-1,sample;
 function expand(row,j){
  nodes++;
  if(!squareFree(row))return;
  if(j===plans.length){
   if(geometric&&row.some((w,k)=>row.some((v,j)=>j!==k&&(v&w&left(w)&right(w))!==0)))return;
   if(orderOK&&!orderOK(row))return;
   const total=E.length+row.reduce((n,s)=>n+pop(s),0);
   maxEdges=Math.max(total,maxEdges);
   if(total>=20){models++;if(onModel)onModel(row,total);if(!sample)sample=row.slice();}
   return;
  }
  const {v,cur,filters,allowed}=plans[j],bit=1<<v;
  const groups=[];for(const s of row){const last=groups[groups.length-1];if(last&&last[0]===s)last[1]++;else groups.push([s,1]);}
  const partial=[];
  function select(k,degree){
   if(k===groups.length){
    if(degree===0)return;
    if(!filters.every(f=>f.keys.has(key(partial.map(s=>s&f.mask)))))return;
    expand(partial.slice().sort((a,b)=>a-b),j+1);return;
   }
   const [w,n]=groups[k],min=allowed.has(w)?0:n,max=allowed.has(w|bit)?n:0;
   for(let take=min;take<=max;take++){
    const l=partial.length;
    for(let h=0;h<n-take;h++)partial.push(w);
    for(let h=0;h<take;h++)partial.push(w|bit);
    select(k+1,degree+take);
    partial.length=l;
   }
  }
  select(0,0);
 }
 for(const row of dom[start])expand([...row,0,0,0,0].sort((a,b)=>a-b),0);
 return {nodes,models,maxEdges,sample,order};
}
module.exports={solve};
if(require.main===module){const C=catalogue();console.log(JSON.stringify(solve(Number(process.argv[2]),Number(process.argv[3]),C)));}
