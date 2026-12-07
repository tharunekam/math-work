#!/usr/bin/env node
"use strict";

// Enumerate distinct oblong inventories which tile parent × (parent+1).
// The triangular-area recursion chooses labels in decreasing order. If the two
// largest shorter sides sum to more than the longer board side, those two
// rectangles overlap in both projections, so the inventory cannot be packed.
//
// Each one-dimensional sweep packs the correct widths for the full lifetimes
// of the chosen tiles. At every starting height the newly free width must be
// filled exactly. Looking ahead to each end event gives another necessary sum
// of widths from the still unstarted inventory. Passing two separate sweeps
// only makes a candidate for the geometric search.
//
// In the exact search the top of each occupied column is recorded. The
// leftmost cell of the lowest unfilled row lies at the lower left of its
// covering tile. Enumerating all its fitting dimensions therefore covers all
// tilings. Reflections can put the least corner label at the lower left. Both
// orientations are retained on a nonsquare board. The memoized state retains
// that label, the entire ordered skyline, and the exact remaining inventory.
// The final loop checks each reported board against every unit cell.

function areaCandidates(k) {
  const target=k*(k+1)/2, weights=Array.from({length:k},(_,n)=>n*(n+1)/2);
  const sums=weights.map((_,m)=>m*(m+1)*(m+2)/6);
  const all=[],pick=[];
  function visit(bound,left) {
    if(!left){all.push(pick.slice().reverse());return;}
    if(bound<1||left>sums[bound])return;
    for(let n=bound;n>=1;n--){
      const w=weights[n];if(w>left)continue;
      if(left-w>sums[n-1])break;
      pick.push(n);visit(n-1,left-w);pick.pop();
    }
  }
  visit(k-1,target);
  return all;
}

function exactSpanTest(width,sizes) {
  const all=(1<<sizes.length)-1;
  const words=Math.floor(width/32)+1, reachable=new Uint32Array((all+1)*words);
  reachable[0]=1;
  for(let mask=1;mask<=all;mask++){
    const bit=mask&-mask, i=31-Math.clz32(bit), from=(mask-bit)*words,to=mask*words;
    for(let j=0;j<words;j++){
      let v=reachable[from+j];
      for(let w=sizes[i];w<=sizes[i]+1;w++){
        const p=j-(w>>>5),s=w&31;
        if(p>=0)v|=reachable[from+p]<<s;
        if(p>0&&s)v|=reachable[from+p-1]>>>(32-s);
      }
      reachable[to+j]=v;
    }
  }
  function has(mask,w){return (reachable[mask*words+(w>>>5)]>>>(w&31))&1;}
  return has;
}

function admitsAxisSchedule(width, height, sizes) {
  const count=sizes.length, all=(1<<count)-1, events=new Uint16Array(height+1);
  events[0]=width;
  const has=exactSpanTest(width,sizes);
  const cache=new Set();let calls=0;
  function visit(y,remaining){
    calls++;
    while(y<height&&!events[y])y++;
    if(y===height)return remaining===0 && events[y]===width;
    if(remaining&&sizes[31-Math.clz32(remaining)]>height-y)return false;
    let span=0,key=String(remaining)+":"+y;
    for(let j=y;j<height;j++){
      if(events[j]){
        span+=events[j];if(!has(remaining,span))return false;
        key+="/"+j+","+events[j];
      }
    }
    if(cache.has(key))return false;
    function fill(free,mask,i){
      if(!free)return visit(y+1,mask);
      let possible=mask&((1<<(i+1))-1);
      if(!has(possible,free))return false;
      while(possible){
        const idx=31-Math.clz32(possible),bit=1<<idx,k=sizes[idx];
        possible^=bit;
        for(let rot=0;rot<=1;rot++){
          const w=k+rot,h=k+1-rot;
          if(w>free||y+h>height)continue;
          events[y+h]+=w;
          const yes=fill(free-w,mask^bit,idx-1);
          events[y+h]-=w;
          if(yes)return true;
        }
      }
      return false;
    }
    const yes=fill(events[y],remaining,count-1);
    if(!yes&&cache.size<200000)cache.add(key);
    return yes;
  }
  const possible=visit(0,all);
  return {possible,calls};
}

function solveRectangle(width, height, numbers, nodeLimit = Infinity, corner = 0) {
  const n = numbers.length, all = (1 << n) - 1;
  if (numbers.reduce((a,k) => a+k*(k+1),0) !== width*height) throw Error("Area mismatch");
  const words = Math.floor(Math.max(width,height)/32)+1, reach = new Uint32Array((all+1)*words);
  reach[0]=1;
  function has(mask, value) {return (reach[mask*words+(value>>>5)] >>> (value&31))&1;}
  for(let mask=1;mask<=all;mask++){
    const l=mask&-mask, i=31-Math.clz32(l), off=(mask-l)*words,to=mask*words;
    for(let j=0;j<words;j++){
      let v=reach[off+j];
      for(let size=numbers[i];size<=numbers[i]+1;size++){
        const k=j-(size>>>5), shift=size&31;
        if(k>=0)v|=reach[off+k]<<shift;
        if(k>0&&shift)v|=reach[off+k-1]>>>(32-shift);
      }
      reach[to+j]=v;
    }
  }
  const stack=[], cache=new Set(), byCorner={};
  let calls=0,solution=null,stopped=false;
  // Each segment contains its width followed by the height of its filled prefix.
  function visit(rem,sky) {
    if(!rem){solution=stack.map(p=>p.slice());return true;}
    if(++calls>nodeLimit){stopped=true;return false;}
    let pivot=0,x=0,left=0,y=height;
    for(let j=0;j<sky.length;j+=2){
      const h=sky[j+1];if(!has(rem,height-h))return false;
      if(h<y){pivot=j;x=left;y=h;}
      left+=sky[j];
    }
    const gap=sky[pivot];
    for(let j=0;j<sky.length;j+=2){
      const h=sky[j+1];if(h===height)continue;
      let seen=false;for(let k=1;k<j;k+=2){if(sky[k]===h){seen=true;break;}}
      if(seen)continue;
      let span=0;
      for(let k=0;k<=sky.length;k+=2){if(k<sky.length&&sky[k+1]<=h){span+=sky[k];}
        else if(span){if(!has(rem,span))return false;span=0;}}
    }
    let key;
    if(stack.length>=3&&cache.size<300000){
      key=String(stack[0][0])+":"+String(rem)+":"+String.fromCharCode(...sky);if(cache.has(key))return false;
    }
    for(let i=n-1;i>=0;i--){
      const b=1<<i;if(!(rem&b))continue;const k=numbers[i];
      if(!stack.length&&corner&&corner!==k)continue;
      for(let rot=0;rot<=1;rot++){
        if(width===height&&!stack.length&&rot)continue;
        const w=k+rot,h=k+1-rot;
        if(w>gap||y+h>height)continue;
        if(stack.length&&k<stack[0][0]&&(x===0||x+w===width)&&(y===0||y+h===height))continue;
        if(!has(rem-b,gap-w)||!has(rem-b,height-y-h))continue;
        const next=sky.slice(0,pivot);
        function push(width,height){if(!width)return;if(next.length&&next[next.length-1]===height)next[next.length-2]+=width;else next.push(width,height);}
        push(w,y+h);push(gap-w,y);
        for(let j=pivot+2;j<sky.length;j+=2)push(sky[j],sky[j+1]);
        const before=calls;
        stack.push([k,x,y,w,h]);const yes=visit(rem-b,next);stack.pop();
        if(!stack.length)byCorner[k]=calls-before;
        if(yes)return true;if(stopped)return false;
      }
    }
    if(key!==undefined)cache.add(key);return false;
  }
  visit(all,[width,0]);
  return {width,height,numbers,calls,complete:!stopped,solution,byCorner};
}

function donorSurvey(parent) {
  const all=areaCandidates(parent);
  const receipts={parent,areaCandidates:all.length,pairFits:0,firstProjection:0,
    bothProjections:0,eventNodes:0,geometricNodes:0,donors:[]};
  for(const labels of all){
    if(labels.at(-1)+labels.at(-2)>parent+1)continue;
    receipts.pairFits++;
    const a=admitsAxisSchedule(parent,parent+1,labels);
    receipts.eventNodes+=a.calls;
    if(!a.possible)continue;
    receipts.firstProjection++;
    const b=admitsAxisSchedule(parent+1,parent,labels);
    receipts.eventNodes+=b.calls;
    if(!b.possible)continue;
    receipts.bothProjections++;
    const result=solveRectangle(parent,parent+1,labels);
    receipts.geometricNodes+=result.calls;
    if(!result.complete)throw Error("Unfinished geometry");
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
module.exports={areaCandidates,admitsAxisSchedule,exactSpanTest};

if(require.main===module){
  const targets = process.argv.slice(2).map(Number);
  if (!targets.length) targets.push(35, 36, 37, 38, 39);
  if (targets.some(n => !Number.isSafeInteger(n) || n < 2 || n > 39))
    throw Error("This survey covers integer parent sizes 2 to 39");
  console.log(JSON.stringify(targets.map(donorSurvey), null, 2));
}
