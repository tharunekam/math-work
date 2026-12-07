#!/usr/bin/env node
"use strict";
// Enumerate exact event schedules on one axis, then realize the prescribed
// orientations and starting heights on a second axis. Failure of a coordinate
// realization has no effect on the cache of purely impossible event states.
const {areaCandidates,admitsAxisSchedule,exactSpanTest}=require("./enumerate-oblong-donors-36-39.js");

function realizeSchedule(width,height,labels,plan,work) {
  const skyline=new Uint16Array(width),placed=[];
  function go(mask){
    work.coordinateNodes++;
    if(!mask)return placed.map(p=>p.slice());
    let y=height,x=0;
    for(let j=0;j<width;j++)if(skyline[j]<y){y=skyline[j];x=j;}
    let end=x+1;while(end<width&&skyline[end]===y)end++;
    for(let pending=mask;pending;){
      const i=31-Math.clz32(pending),b=1<<i;
      pending^=b;
      const p=plan[i],w=p[1],h=p[2];
      if(p[0]!==y||x+w>end)continue;
      skyline.fill(y+h,x,x+w);placed.push([labels[i],x,y,w,h]);
      const result=go(mask^b);
      placed.pop();skyline.fill(y,x,x+w);
      if(result)return result;
    }
    return null;
  }
  return go((1<<labels.length)-1);
}

function solveBySchedules(width,height,sizes) {
  const count=sizes.length, all=(1<<count)-1;
  if(sizes.reduce((sum,k)=>sum+k*(k+1),0)!==width*height)throw Error("Area mismatch");
  const events=new Uint16Array(height+1),plan=new Array(count);
  const work={eventNodes:0,coordinateNodes:0,completeSchedules:0};
  events[0]=width;
  const has=exactSpanTest(width,sizes);
  const noProjection=new Set();let placement=null;
  // 0 = no projected completion, 1 = some completed projection, 2 = realized.
  function visit(y,remaining){
    work.eventNodes++;
    while(y<height&&!events[y])y++;
    if(y===height){
      if(remaining||events[y]!==width)return 0;
      work.completeSchedules++;
      placement=realizeSchedule(width,height,sizes,plan,work);
      return placement?2:1;
    }
    if(remaining&&sizes[31-Math.clz32(remaining)]>height-y)return 0;
    let span=0,key=String(remaining)+":"+y;
    for(let j=y;j<height;j++)if(events[j]){
      span+=events[j];if(!has(remaining,span))return 0;
      key+="/"+j+","+events[j];
    }
    if(noProjection.has(key))return 0;
    function fill(free,mask,i){
      if(!free)return visit(y+1,mask);
      let possible=mask&((1<<(i+1))-1),status=0;
      if(!has(possible,free))return 0;
      while(possible){
        const idx=31-Math.clz32(possible),bit=1<<idx,k=sizes[idx];
        possible^=bit;
        for(let rot=0;rot<=1;rot++){
          const w=k+rot,h=k+1-rot;
          if(w>free||y+h>height)continue;
          plan[idx]=[y,w,h];events[y+h]+=w;
          const result=fill(free-w,mask^bit,idx-1);
          events[y+h]-=w;
          if(result===2)return 2;
          if(result===1)status=1;
        }
      }
      return status;
    }
    const status=fill(events[y],remaining,count-1);
    if(!status&&noProjection.size<300000)noProjection.add(key);
    return status;
  }
  const result=visit(0,all);
  return {solution:result===2?placement:null,...work};
}

function donorSurvey(parent) {
  const all=areaCandidates(parent);
  const receipts={parent,areaCandidates:all.length,pairFits:0,firstProjection:0,
    bothProjections:0,eventNodes:0,geometricNodes:0,schedulesRealizedOrTested:0,donors:[]};
  for(const labels of all){
    if(labels.at(-1)+labels.at(-2)>parent+1)continue;
    receipts.pairFits++;
    const a=admitsAxisSchedule(parent,parent+1,labels);
    receipts.eventNodes+=a.calls;
    if(!a.possible)continue;
    receipts.firstProjection++;
    const result=solveBySchedules(parent+1,parent,labels);
    receipts.eventNodes+=result.eventNodes;
    receipts.geometricNodes+=result.coordinateNodes;
    receipts.schedulesRealizedOrTested+=result.completeSchedules;
    if(!result.completeSchedules)continue;
    receipts.bothProjections++;
    if(result.solution)result.solution=result.solution.map(([k,x,y,w,h])=>[k,y,x,h,w]);
    if(result.solution){
      const cells=new Uint8Array(parent*(parent+1));
      const seen=new Set();
      for(const [k,x,y,w,h] of result.solution){
        if(seen.has(k)||!labels.includes(k)||Math.min(w,h)!==k||Math.max(w,h)!==k+1||
           x<0||y<0||x+w>parent||y+h>parent+1)throw Error("Invalid oblong");
        seen.add(k);
        for(let j=y;j<y+h;j++)for(let i=x;i<x+w;i++)if(cells[j*parent+i]++)throw Error("Overlap");
      }
      if(seen.size!==labels.length||!cells.every(n=>n===1))throw Error("Incomplete coverage");
      receipts.donors.push({labels,mask:"0x"+labels.reduce((s,k)=>s|(1n<<BigInt(k-1)),0n).toString(16),
        placements:result.solution});
    }
  }
  return receipts;
}
if(require.main===module){
  const targets=process.argv.slice(2).map(Number);
  if(!targets.length)targets.push(40,41,42,43);
  if(targets.some(n=>!Number.isSafeInteger(n)||n<2||n>60))
    throw Error("The uint32 inventory model here has been sized for parent labels up to 60");
  console.log(JSON.stringify(targets.map(donorSurvey),null,2));
}
