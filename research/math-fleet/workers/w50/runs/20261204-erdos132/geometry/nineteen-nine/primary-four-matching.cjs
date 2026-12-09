'use strict';
function verify(){
 const bit=i=>1<<i,T=Array.from({length:16},(_,s)=>s|((15^s)<<4));
 const edges=Array.from({length:8},(_,i)=>bit(i)|bit((i+3)%8));
 const cuts=Array.from({length:256},(_,h)=>Math.min(...T.map(t=>edges.filter((e,i)=>(h>>i&1)&&(e&t)!==e&&(e&t)!==0).length)));
 if(cuts[255]!==2||cuts.slice(0,255).some(x=>x>1))throw Error('cut covering failed');
 const masks=[0,...Array.from({length:8},(_,i)=>bit(i)),...Array.from({length:8},(_,i)=>bit(i)|bit((i+1)%8))];
 const vec=masks.map(m=>T.map(t=>Number(!!(t&m)))),score=Array(16).fill(0),list=[],solutions=[];
 function visit(lo,n,cover){if(score.some(s=>s>4||s+9-n<4))return;
  if(n===9){if(cover===255)solutions.push(list.slice());return;}
  for(let j=lo;j<masks.length;j++){list.push(masks[j]);for(let t=0;t<16;t++)score[t]+=vec[j][t];visit(j,n+1,cover|masks[j]);for(let t=0;t<16;t++)score[t]-=vec[j][t];list.pop();}}
 visit(0,0,0);
 if(solutions.length!==1||solutions[0].join(',')!=='0,1,2,4,8,16,32,64,128')throw Error('spoke counts');
 return {maximumCutMinimum:Math.max(...cuts),full:cuts[255],missingEdgeMaximum:Math.max(...cuts.slice(0,255)),oneInternalEdgeSpokes:solutions[0],oneInternalEdgeMinimumOldChords:20-1-8-4,twoInternalEdgesOldChords:8};
}
module.exports={verify};
if(require.main===module)console.log(JSON.stringify(verify()));
