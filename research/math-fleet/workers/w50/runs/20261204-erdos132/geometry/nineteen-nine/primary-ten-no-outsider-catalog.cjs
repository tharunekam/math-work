'use strict';
const {graphOrbits,coverAtMost}=require('./diameter-blocks.cjs');
const {layout}=require('./primary-eight-one-outsider-edge.cjs');
const {reduce}=require('./primary-ten-outsider-count.cjs');

const bits=(mask,n=10)=>Array.from({length:n},(_,i)=>i).filter(i=>(mask>>i)&1);
const weight=mask=>bits(mask).length;
const key=row=>row.slice().sort((a,b)=>a-b).join(',');
function pack(mask,order){
 return order.reduce((out,v,i)=>out|(((mask>>v)&1)<<i),0);
}
function pairs(order){
 const out=[];
 for(let i=0;i<order.length;i++)for(let j=i+1;j<order.length;j++)out.push((1<<order[i])|(1<<order[j]));
 return out;
}
// Shapes are the full ten-endpoint diameter graphs of fourteen sites in at most eight distances.
// Use all cover-five shapes; allowing additional graphs only enlarges the search.
function catalogue(excluded=[]){
 const sets=new Map();
 for(const [i,E] of graphOrbits(10,8,10).entries()){
  if(excluded.includes(i)||coverAtMost(E,4))continue;
  const edges=new Set(E.map(([a,b])=>(1<<a)|(1<<b)));
  for(let u=0;u<1024;u++){
   if(weight(u)!==5||[...edges].some(e=>(e&u)===e))continue;
   const old=bits(1023^u),other=bits(u);
   for(let rot=0;rot<5;rot++)for(const dir of [1,-1]){
    const order=old.map((v,j)=>old[(rot+5+dir*j)%5]);
    const H=pairs(order).reduce((mask,e,j)=>mask|(Number(edges.has(e))<<j),0);
    const row=other.map(v=>order.reduce((mask,x,j)=>mask|(Number(edges.has((1<<v)|(1<<x)))<<j),0));
    if(row.some(x=>x===0))throw Error('secondary endpoint has no spoke');
    if(!sets.has(H))sets.set(H,new Map());
    sets.get(H).set(key(row),row.slice().sort((a,b)=>a-b));
   }
  }
 }
 return new Map([...sets].map(([h,s])=>[h,[...s.values()]]));
}
function filterByOverlap(domains,trans){
 const stages=[],n=domains.length;
 for(;;){
  const prev=domains.map(rows=>rows.length);
  if(prev.includes(0))return false;
  stages.push(prev.reduce((a,b)=>a+b,0));
  let changed=false;
  for(let i=0;i<n;i++)for(let j=0;j<i;j++){
   const m=trans[i]&trans[j];if(!m)continue;
   const project=rows=>rows.map(row=>key(row.map(s=>s&m)));
   const a=project(domains[i]),b=project(domains[j]),A=new Set(a),B=new Set(b);
   const ai=domains[i].filter((row,k)=>B.has(a[k])),bj=domains[j].filter((row,k)=>A.has(b[k]));
   if(!ai.length||!bj.length)return false;
   changed||=ai.length!==a.length||bj.length!==b.length;
   domains[i]=ai;domains[j]=bj;
  }
  if(!changed)return stages;
 }
}
function runOne(i,C=catalogue()){
 const D=graphOrbits(10,9,11)[i],q=layout(10,D),r=reduce(q),trans=q.signed;
 if(r.witness)return {i,reason:'disjoint hits',survivors:[]};
 const data=trans.map(t=>{
  const order=bits(t),P=pairs(order),allowed=new Set(r.W.map(w=>w&t));
  const unpack=x=>bits(x,5).reduce((m,k)=>m|(1<<order[k]),0);
  return new Map([...C].map(([h,rows])=>[h,rows.map(row=>row.map(unpack))
    .filter(row=>row.every(s=>allowed.has(s))&&order.every(v=>row.some(s=>(s>>v)&1)))]));
 });
 const oldPair=trans.map(t=>pairs(bits(t))),survivors=[];
 let positive=0,consistent=0;
 for(let H=0;H<2**q.H.length;H++){
  const real=new Set(q.H.filter((e,k)=>(H>>k)&1));
  const ds=trans.map((t,j)=>{
   const h=oldPair[j].reduce((m,e,k)=>m|(Number(real.has(e))<<k),0);
   return (data[j].get(h)||[]).slice();
  });
  if(ds.some(d=>!d.length))continue;
  positive++;
  const stages=filterByOverlap(ds,trans);
  if(!stages)continue;
  consistent++;
  const max=Array.from({length:10},(_,v)=>{
   const t=trans.findIndex(s=>(s>>v)&1);
   if(t<0)return 9;
   return Math.max(...ds[t].map(row=>row.filter(s=>(s>>v)&1).length));
  });
  if(real.size+max.reduce((a,b)=>a+b,0)<20)continue;
  survivors.push({H,rows:ds.map(d=>d.length),max});
 }
 return {i,transversals:trans.length,globalEdgeModels:2**q.H.length,positive,consistent,survivors};
}
function run(){
 const C=catalogue();
 return {secondaryOldPatterns:C.size,secondaryRows:[...C.values()].reduce((s,rows)=>s+rows.length,0),
  primary:graphOrbits(10,9,11).flatMap((D,i)=>coverAtMost(D,4)?[]:[runOne(i,C)])};
}
module.exports={catalogue,runOne,run};
if(require.main===module)console.log(JSON.stringify(run()));
