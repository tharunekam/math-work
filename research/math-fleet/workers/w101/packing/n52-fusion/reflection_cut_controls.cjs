"use strict";
const {mirror,cost,optimizeReflection}=require("./reflection_cut.cjs");
let seed=389552801;const rnd=n=>((seed=(Math.imul(1664525,seed)+1013904223)>>>0)%n);
let subsets=0,improvements=0,negative=0;const counts={};
for(let trial=0;trial<128;trial++){
 const side=5+rnd(8),n=2+rnd(6),board=[];
 for(let i=0;i<n;i++){
   const width=1+rnd(Math.min(4,side)),height=1+rnd(Math.min(4,side));
   board.push({k:i+1,width,height,x:rnd(side-width+1),y:rnd(side-height+1)});
 }
 for(const g of [{kind:"vertical",a:rnd(2*side+1)},{kind:"horizontal",a:rnd(2*side+1)},
   {kind:"diagonal",a:rnd(2*side+1)-side},{kind:"antidiagonal",a:rnd(2*side+1)},
   {kind:"halfturn",a:rnd(2*side+1),b:rnd(2*side+1)}]){
   const q=board.map(p=>mirror(p,g));
   if(JSON.stringify(q.map(p=>mirror(p,g)))!==JSON.stringify(board))throw Error("Involution failed");
   let best=cost(board);
   for(let m=0;m<2**n;m++){subsets++;
     const b=board.map((p,i)=>m>>i&1?q[i]:p);
     if(b.some(p=>p.x<0||p.y<0||p.x+p.width>side||p.y+p.height>side))continue;
     best=Math.min(best,cost(b));
   }
   const r=optimizeReflection(side,board,g);
   if(!r.complete||best!==r.best||cost(r.board)!==best)throw Error("Subset oracle disagrees");
   if(best<r.old)improvements++;
   if(r.cover)negative++;
   counts[g.kind]=(counts[g.kind]||0)+1;
 }
}
module.exports={seed:389552801,checks:640,counts,subsets,improvements,negative_edge_cover:negative};