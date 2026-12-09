'use strict';
const {graphOrbits,coverAtMost}=require('./diameter-blocks.cjs');
const {layout}=require('./primary-eight-one-outsider-edge.cjs');

// Every independent choice T of five old sites hits exactly five outsider spoke masks.
function reduce(q){
 const T=q.signed;
 let W=q.patterns.slice();
 const cuts=[];
 for(;;){
  const hit=T.map(t=>W.map(w=>Number(Boolean(t&w)))),pairs=[];
  for(let a=0;a<T.length;a++)for(let b=0;b<=a;b++){
   pairs.push({a,b,count:hit[a].map((v,j)=>v+hit[b][j])});
  }
  const drop=new Set();
  for(let j=0;j<pairs.length;j++)for(let k=0;k<j;k++){
   const x=pairs[j],y=pairs[k];let less=false,more=false;
   for(let z=0;z<W.length&&!(less&&more);z++){
    less||=x.count[z]<y.count[z];more||=x.count[z]>y.count[z];
   }
   if(less===more)continue;
   const removed=W.filter((w,z)=>x.count[z]!==y.count[z]&&!drop.has(w));
   if(removed.length){for(const w of removed)drop.add(w);
    cuts.push({a:[T[x.a],T[x.b]],b:[T[y.a],T[y.b]],removed});}
  }
  if(!drop.size)break;
  W=W.filter(w=>!drop.has(w));
 }
 let witness=null;
 for(const t of T)for(const u of T)if(!W.some(w=>(w&t)&&(w&u)))witness=[t,u];
 return {W,cuts,witness};
}
function run(){
 return graphOrbits(10,9,11).flatMap((D,i)=>{
  if(coverAtMost(D,4))return [];
  if(!Array.from({length:5},(_,a)=>D.some(([x,y])=>x===a&&y===a+5)).every(Boolean))throw Error('missing opposite primary pair');
  const q=layout(10,D);
  return [{i,diameters:D.length,transversals:q.signed.length,initial:q.patterns.length,...reduce(q)}];
 });
}
module.exports={reduce,run};
if(require.main===module)console.log(JSON.stringify(run()));
