"use strict";
const {bestSeparatePair,energy,overlap}=require("./separate_pair.cjs");

// Assign sorted labels to a subset of geometric slots by minimum squared
// side change. Unoccupied seed slots may be discarded. Additional labels
// get a legal starting corner before their first global relocation.
function slotBoard(side, labels, original, preserveCommon) {
  const copy=(p,k)=>{const width=k+Number(p.width>p.height),height=2*k+1-width;
    return {k,x:Math.max(0,Math.min(side-width,Math.round(p.x+(p.width-width)/2))),y:Math.max(0,Math.min(side-height,Math.round(p.y+(p.height-height)/2))),width,height};};
  const target=new Set(labels),fixed=preserveCommon?original.filter(p=>target.has(p.k)):[];
  const fixedKeys=new Set(fixed.map(p=>p.k));
  const a=original.filter(p=>!fixedKeys.has(p.k)).sort((a,b)=>a.k-b.k);
  const b=labels.filter(k=>!fixedKeys.has(k)).sort((a,b)=>a-b);
  const table=Array.from({length:a.length+1},()=>Array(b.length+1).fill(Infinity));
  const prev=Array.from({length:a.length+1},()=>Array(b.length+1));
  table[0][0]=0;
  function offer(i,j,v,move){if(v<table[i][j]){table[i][j]=v;prev[i][j]=move;}}
  for(let i=0;i<=a.length;i++)for(let j=0;j<=b.length;j++){
    const t=table[i][j];if(!Number.isFinite(t))continue;
    if(i<a.length&&j<b.length)offer(i+1,j+1,t+(a[i].k-b[j])**2,"pair");
    if(a.length>b.length&&i<a.length)offer(i+1,j,t+0.01*a[i].k**2,"drop");
    if(b.length>a.length&&j<b.length)offer(i,j+1,t+0.01*b[j]**2,"new");
  }
  let i=a.length,j=b.length;const board=fixed.map(p=>({...p}));
  while(i||j){const act=prev[i][j];if(act==="pair"){board.push(copy(a[--i],b[--j]));}
    else if(act==="drop")i--;
    else if(act==="new"){const k=b[--j];board.push({k,x:0,y:0,width:k,height:k+1});}
    else throw Error("Slot assignment is incomplete");
  }
  return board.sort((a,b)=>a.k-b.k);
}

function descend(side,initial,steps,seed){
  let state=seed>>>0;const rand=()=>((state=Math.imul(state,1664525)+1013904223>>>0)/4294967296);
  let board=initial.map(p=>({...p})),cost=energy(board),bestCost=cost,best=board.slice();
  const milestones=[[0,cost]], tried=new Set();
  for(let step=1;step<=steps&&bestCost;step++){
    const bad=board.map((p,i)=>board.reduce((n,t,j)=>n+(j===i?0:overlap(p,t)),0));
    const weighted=bad.reduce((a,b)=>a+b,0);let v=rand()*weighted,i=0;
    while(i<bad.length-1&&v>=bad[i])v-=bad[i++];
    let j=Math.floor(rand()*(board.length-1));if(j>=i)j++;
    const key=Math.min(i,j)*board.length+Math.max(i,j);
    if(tried.has(key)&&step%6)continue;
    const out=bestSeparatePair(side,board,i,j,rand);
    if(!out)continue;
    const prior=bad[i]+bad[j]-overlap(board[i],board[j]),delta=out.cost-prior;
    if(delta>0&&rand()>=Math.exp(-delta/(1+12*(1-(step%100)/100)**2))){tried.add(key);continue;}
    const changed=(p,q)=>p.x!==q.x||p.y!==q.y||p.width!==q.width;
    if(changed(board[i],out.a)||changed(board[j],out.b))tried.clear();else tried.add(key);
    board[i]=out.a;board[j]=out.b;cost+=delta;
    if(cost<bestCost){bestCost=cost;best=board.slice();milestones.push([step,cost]);}
    if(step%100===0&&cost>bestCost){board=best.slice();cost=bestCost;tried.clear();}
  }
  if(energy(best)!==bestCost)throw Error("Pair objective disagrees with full geometry");
  return {best,initial:energy(initial),energy:bestCost,milestones};
}
module.exports={slotBoard,descend};
