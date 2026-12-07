"use strict";

// Complete a prescribed skyline using each distinct normalized k-by-2k
// domino once. The first uncovered cell in the lowest row fixes the lower
// left corner of its tile. The skyline starts at zero on the empty cells.
function fillSkyline(D,profile,input) {
  const ks=input.slice().sort((a,b)=>b-a),sky=Int16Array.from(profile),trail=[];
  if(sky.length!==D||profile.some(y=>y<0||y>D)||new Set(ks).size!==ks.length)throw Error("Invalid profile");
  if(profile.reduce((s,h)=>s+D-h,0)!==ks.reduce((s,k)=>s+2*k*k,0))return {nodes:0,tiles:null};
  if(ks.length>25)throw Error("Local inventory exceeds bit mask");
  let nodes=0;
  function visit(mask){
    nodes++;
    if(!mask)return Array.from(sky).every(h=>h===D);
    let x=0;
    for(let i=1;i<D;i++)if(sky[i]<sky[x])x=i;
    const y=sky[x];let right=x;while(right<D&&sky[right]===y)right++;
    for(let j=0;j<ks.length;j++)if(mask>>j&1){
      const k=ks[j];
      for(const w of [2*k,k]){
        const h=3*k-w;if(x+w>right||y+h>D)continue;
        sky.fill(y+h,x,x+w);trail.push([k,x,y,w,h]);
        if(visit(mask^(1<<j)))return true;
        trail.pop();sky.fill(y,x,x+w);
      }
    }
    return false;
  }
  const found=visit((1<<ks.length)-1);
  return {nodes,tiles:found?trail.slice():null};
}

// The three single oblongs have transverse sides 2a, 2b, 2c where c=a+b.
// Place the largest on the left, with the other two stacked on its right.
// Both exposed widths and both heights are even, so the complementary
// staircase scales by exactly two before the remaining dominoes are placed.
function patch(q) {
  const {D,a,b,c,e}=q;
  if(a>=b||a+b!==c||e.length!==3||e.some(x=>Math.abs(x)!==1))throw Error("Invalid raw patch");
  const hi=c+b+(e[2]+e[1])/2,lo=c+a+(e[2]+e[0])/2;
  if(hi>D||lo>hi||c>D)return null;
  const tile=(i,eps,x,y)=>[2*i-(eps===-1?1:0),x,y,2*i+eps,2*i];
  return {sky:Array.from({length:D},(_,x)=>x<lo?c:x<hi?b:0),
    pieces:[tile(c,e[2],0,0),tile(b,e[1],2*c+e[2],0),tile(a,e[0],2*c+e[2],2*b)]};
}
function materialize(D,raw,normalized) {
  const cells=new Uint8Array(4*D*D),output=raw.slice();
  for(const [k,x,y,w,h] of normalized){
    if(w===2*k&&h===k)output.push([2*k-1,2*x,2*y,2*k-1,2*k],[2*k,2*x+2*k-1,2*y,2*k+1,2*k]);
    else if(w===k&&h===2*k)output.push([2*k-1,2*x,2*y,2*k,2*k-1],[2*k,2*x,2*y+2*k-1,2*k,2*k+1]);
    else throw Error("Invalid normalized domino");
  }
  const used=new Set();
  for(const [k,x,y,w,h] of output){
    if(used.has(k)||x<0||y<0||x+w>2*D||y+h>2*D||Math.min(w,h)!==k||Math.max(w,h)!==k+1)throw Error("Invalid raw tile");
    used.add(k);
    for(let v=y;v<y+h;v++)for(let u=x;u<x+w;u++)if(cells[v*2*D+u]++)throw Error("Cell overlap");
  }
  if(cells.some(v=>v!==1))throw Error("Uncovered cell");
  return output;
}
function fixedInventories(scales,order,maxArea) {
  const areaMap=new Map(),stack=[];
  function visit(start,area){
    if(stack.length===order){
      if(!areaMap.has(area))areaMap.set(area,[]);
      areaMap.get(area).push(stack.slice());return;
    }
    for(let i=start;i<=scales.length-(order-stack.length);i++){
      const k=scales[i],next=area+k*k;if(next>maxArea)break;
      stack.push(k);visit(i+1,next);stack.pop();
    }
  }
  visit(0,0);return areaMap;
}
module.exports={fillSkyline,patch,materialize,fixedInventories};