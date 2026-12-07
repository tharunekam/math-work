"use strict";
const {cost}=require("./reflection_cut.cjs");
const {optimizeFusion}=require("./pose_fusion.cjs");
const {slotBoard,descend}=require("./cross_inventory.cjs");

function symmetry(side,tiles,mode) {
  return tiles.map(p=>{
    let {x,y,width,height}=p;
    if(mode&1){[x,y]=[y,x];[width,height]=[height,width];}
    if(mode&2)x=side-width-x;
    if(mode&4)y=side-height-y;
    return {k:p.k,x,y,width,height};
  });
}
function fuseDonors(side,target,donors,steps,seed) {
  const labels=target.map(p=>p.k),all=donors.map(b=>[true,false].map(preserve=>
    slotBoard(side,labels,b,preserve))).flat(),begin=cost(target);
  for(const p of target)if(p.width+p.height!==2*p.k+1||p.width*p.height!==p.k*(p.k+1))throw Error("Invalid oblong");
  if(new Set(labels).size!==labels.length||target.reduce((s,p)=>s+p.width*p.height,0)!==side*side)throw Error("Invalid target inventory");
  let best=target,energy=begin,attempted=0,limited=0,totalCuts=0,improvements=[];
  function accept(b,why){
    const value=cost(b);
    if(value<energy){best=b;energy=value;improvements.push({why,value});}
  }
  // Both pose sets are physical rectangles with identical target labels.
  // An allowed partial symmetry or a fully different neighbor can fix a defect.
  const base=target;
  for(let i=0;i<all.length;i++)for(let mode=0;mode<8;mode++){
    const donor=symmetry(side,all[i],mode),q=optimizeFusion(side,best,donor,{maxCover:8});attempted++;
    if(!q.complete){limited++;continue;}
    totalCuts+=q.cuts;accept(q.board,["fusion",i,mode]);
  }
  if(steps&&energy>0){
    const local=descend(side,best,steps,seed);accept(local.best,["pair",seed]);
    const q=optimizeFusion(side,best,base,{maxCover:9});
    if(q.complete){totalCuts+=q.cuts;accept(q.board,["return"]);}
  }
  return {begin,energy,board:best,attempted,limited,totalCuts,improvements};
}
module.exports={symmetry,fuseDonors};