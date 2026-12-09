'use strict';
const {graphOrbits,coverAtMost}=require('./diameter-blocks.cjs');
const bits=m=>Array.from({length:10},(_,i)=>i).filter(i=>(m>>i)&1);
function cyclicKey(xs){
 let best=Infinity;
 for(let off=0;off<xs.length;off++){
  let v=0;for(let j=0;j<xs.length;j++)v=32*v+xs[(off+j)%xs.length];
  best=Math.min(best,v);
 }
 return best;
}
function orderedCatalogue(excluded){
 const allowed=new Map();
 for(const [i,E] of graphOrbits(10,8,10).entries()){
  if(excluded.includes(i)||coverAtMost(E,4))continue;
  const edges=new Set(E.map(([a,b])=>(1<<a)|(1<<b)));
  for(let u=0;u<1024;u++){
   const others=bits(u);if(others.length!==5||[...edges].some(e=>(e&u)===e))continue;
   const old=bits(1023^u);
   for(const dir of [1,-1])for(let rot=0;rot<5;rot++){
    const seq=old.map((a,j)=>old[(5+rot+dir*j)%5]);let H=0,k=0;
    for(let a=0;a<5;a++)for(let b=a+1;b<5;b++,k++)if(edges.has((1<<seq[a])|(1<<seq[b])))H|=1<<k;
    const ord=dir===1?others:others.slice().reverse();
    const row=ord.map(v=>seq.reduce((m,x,j)=>m|(Number(edges.has((1<<v)|(1<<x)))<<j),0));
    if(!allowed.has(H))allowed.set(H,new Set());
    allowed.get(H).add(cyclicKey(row));
   }
  }
 }
 return allowed;
}
function position(m){
 if(!m)return 100;
 const b=bits(m),start=b.filter(i=>!(m>>((i+9)%10)&1));
 return start.length===1?(2*start[0]+b.length-1)%20:-1;
}
const positions=Array.from({length:1024},(_,m)=>position(m));
function matcher(trans,E,cat){
 const ed=new Set(E);
 const tests=trans.map(t=>{const old=bits(t);let h=0,k=0;
  for(let a=0;a<5;a++)for(let b=a+1;b<5;b++,k++)if(ed.has((1<<old[a])|(1<<old[b])))h|=1<<k;
  const compress=Array.from({length:1024},(_,s)=>old.reduce((m,v,j)=>m|(((s>>v)&1)<<j),0));
  return [compress,cat.get(h)];
 });
 return row=>{
  const active=row.filter(Boolean).sort((a,b)=>positions[a]-positions[b]);
  if(active.some(m=>positions[m]<0))throw Error('noninterval outsider');
  return tests.every(([map,codes])=>{
   if(!codes)return false;
   const s=active.map(m=>map[m]).filter(Boolean);
   return s.length===5&&codes.has(cyclicKey(s));
  });
 };
}
module.exports={orderedCatalogue,matcher};
