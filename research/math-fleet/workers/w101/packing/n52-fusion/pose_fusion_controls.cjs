"use strict";
const {optimizeFusion}=require("./pose_fusion.cjs");
const {cost}=require("./reflection_cut.cjs");
let seed=290531;const rnd=n=>((seed=(Math.imul(seed,1664525)+1013904223)>>>0)%n);
let subsets=0,improvedBoth=0,negative=0,zeroMixed=0;
for(let t=0;t<1200;t++){
  const side=4+rnd(10),n=2+rnd(7),a=[],b=[];
  for(let i=0;i<n;i++){
    let w=1+rnd(Math.min(5,side)),h=1+rnd(Math.min(5,side));
    const pose=()=>({k:i+1,x:rnd(side-w+1),y:rnd(side-h+1),width:w,height:h});
    a.push(pose());if(rnd(2))[w,h]=[h,w];b.push(rnd(6)?pose():a[i]);
  }
  let exact=Infinity;
  for(let m=0;m<2**n;m++){subsets++;exact=Math.min(exact,cost(a.map((p,i)=>m>>i&1?b[i]:p)));}
  const z=optimizeFusion(side,a,b.slice().reverse());
  if(!z.complete||z.best!==exact||cost(z.board)!==exact)throw Error("Independent exhaustive oracle failed");
  if(z.best<Math.min(z.proposal,z.baseline)){improvedBoth++;if(!z.best)zeroMixed++;}
  if(z.cover)negative++;
}
module.exports={seed:290531,problems:1200,subsets,improvedBoth,zeroMixed,negative};